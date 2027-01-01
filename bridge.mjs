#!/usr/bin/env node
/**
 * Universal Home Remote LAN Bridge (Zero npm dependencies — Node.js >= 20)
 *
 * Protocols supported out-of-the-box:
 *   1. Roku ECP-2        (ws://<ip>:8060/ecp-session, SHA-1 challenge-response, Android origin)
 *   2. Amazon Fire TV    (DIAL wake :8009/apps/FireTVRemote + :8080/v1/FireTV HTTPS PIN & control)
 *   3. Android TV / GTV  (Remote Protocol v2 mTLS TLSv1.3 :6467 PIN pairing + :6466 Protobuf stream)
 *   4. LAN Discovery     (GET /api/discover — SSDP + fast port probe across local /24 subnet)
 *
 * Credentials & self-signed mTLS certificates are stored locally in ./certs/ (gitignored).
 */

import http from 'node:http';
import https from 'node:https';
import net from 'node:net';
import tls from 'node:tls';
import dgram from 'node:dgram';
import os from 'node:os';
import crypto from 'node:crypto';
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const PORT = Number(process.env.PORT || 8065);
const CERTS_DIR = process.env.CERTS_DIR || path.join(__dirname, 'certs');
const AUTH_STORE_PATH = path.join(CERTS_DIR, 'devices-auth.json');
const ATV_CERT_PATH = path.join(CERTS_DIR, 'atv-client-cert.json');

const WS_GUID = '258EAFA5-E914-47DA-95CA-C5AB0DC85B11';
const ROKU_RAW_KEY = '95E610D0-7C29-44EF-FB0F-97F1FCE4C297';
const FIRETV_API_KEY = '0987654321';

// ============================================================================
// Persistent Auth & Certificate Store (./certs/ — excluded by .gitignore)
// ============================================================================
function ensureCertsDir() {
  if (!fs.existsSync(CERTS_DIR)) fs.mkdirSync(CERTS_DIR, { recursive: true });
}

function loadAuthStore() {
  try {
    if (!fs.existsSync(AUTH_STORE_PATH)) return { firetv: {}, androidtv: {} };
    const parsed = JSON.parse(fs.readFileSync(AUTH_STORE_PATH, 'utf8'));
    return {
      firetv: parsed.firetv || {},
      androidtv: parsed.androidtv || {}
    };
  } catch {
    return { firetv: {}, androidtv: {} };
  }
}

function saveAuthStore(store) {
  ensureCertsDir();
  fs.writeFileSync(AUTH_STORE_PATH, JSON.stringify(store, null, 2));
}

// Pure-Node ASN.1 DER Self-Signed X.509 v3 RSA-2048 Certificate Generator
function derLen(len) {
  if (len < 128) return Buffer.from([len]);
  const bytes = [];
  let n = len;
  while (n > 0) { bytes.unshift(n & 0xff); n >>= 8; }
  return Buffer.from([0x80 | bytes.length, ...bytes]);
}
const derTag = (tag, body) => Buffer.concat([Buffer.from([tag]), derLen(body.length), body]);
const derSeq = (...items) => derTag(0x30, Buffer.concat(items));
const derSet = (...items) => derTag(0x31, Buffer.concat(items));
const derOid = bytes => derTag(0x06, Buffer.from(bytes));
const derUtf8 = str => derTag(0x0c, Buffer.from(str, 'utf8'));
const derUtcTime = str => derTag(0x17, Buffer.from(str, 'ascii'));
const derBitString = buf => derTag(0x03, Buffer.concat([Buffer.from([0x00]), buf]));
const derInt = buf => {
  let b = Buffer.isBuffer(buf) ? buf : Buffer.from([buf]);
  let i = 0;
  while (i < b.length - 1 && b[i] === 0) i++;
  if (i > 0) b = b.subarray(i);
  if (b[0] & 0x80) b = Buffer.concat([Buffer.from([0x00]), b]);
  return derTag(0x02, b);
};

export function generateSelfSignedCert(commonName = 'atvremote') {
  const { publicKey, privateKey } = crypto.generateKeyPairSync('rsa', { modulusLength: 2048 });
  const spkiDer = publicKey.export({ type: 'spki', format: 'der' });
  const keyPem = privateKey.export({ type: 'pkcs8', format: 'pem' });
  const sigAlg = derSeq(derOid([0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x0b]), Buffer.from([0x05, 0x00]));
  const name = derSeq(derSet(derSeq(derOid([0x55, 0x04, 0x03]), derUtf8(commonName))));
  const validity = derSeq(derUtcTime('240101000000Z'), derUtcTime('491231235959Z'));
  const version = derTag(0xa0, derInt(2));
  const serial = derInt(crypto.randomBytes(12));
  const tbs = derSeq(version, serial, sigAlg, name, validity, name, spkiDer);
  const sig = crypto.sign('sha256', tbs, privateKey);
  const certDer = derSeq(tbs, sigAlg, derBitString(sig));
  const b64 = certDer.toString('base64').match(/.{1,64}/g).join('\n');
  return {
    cert: `-----BEGIN CERTIFICATE-----\n${b64}\n-----END CERTIFICATE-----\n`,
    key: keyPem
  };
}

function getAtvClientCredentials() {
  ensureCertsDir();
  try {
    if (fs.existsSync(ATV_CERT_PATH)) {
      const saved = JSON.parse(fs.readFileSync(ATV_CERT_PATH, 'utf8'));
      if (saved.cert && saved.key) return saved;
    }
  } catch {}
  const creds = generateSelfSignedCert('atvremote');
  fs.writeFileSync(ATV_CERT_PATH, JSON.stringify(creds, null, 2));
  return creds;
}

// ============================================================================
// RFC 6455 WebSocket Frame Helpers
// ============================================================================
export function encodeWsFrame(payload, opcode = 0x01, maskOutput = false) {
  const data = Buffer.isBuffer(payload) ? payload : Buffer.from(String(payload), 'utf8');
  const len = data.length;
  let headerLen = 2;
  if (len >= 126 && len < 65536) headerLen = 4;
  else if (len >= 65536) headerLen = 10;

  const maskBytes = maskOutput ? crypto.randomBytes(4) : null;
  const frame = Buffer.alloc(headerLen + (maskOutput ? 4 : 0) + len);
  frame[0] = 0x80 | (opcode & 0x0f);

  const maskBit = maskOutput ? 0x80 : 0x00;
  if (len < 126) {
    frame[1] = maskBit | len;
  } else if (len < 65536) {
    frame[1] = maskBit | 126;
    frame.writeUInt16BE(len, 2);
  } else {
    frame[1] = maskBit | 127;
    frame.writeBigUInt64BE(BigInt(len), 2);
  }

  let offset = headerLen;
  if (maskOutput && maskBytes) {
    maskBytes.copy(frame, offset);
    offset += 4;
    for (let i = 0; i < len; i++) frame[offset + i] = data[i] ^ maskBytes[i & 3];
  } else {
    data.copy(frame, offset);
  }
  return frame;
}

export class WsFrameParser {
  constructor(onFrame) {
    this.buf = Buffer.alloc(0);
    this.onFrame = onFrame;
  }
  push(chunk) {
    this.buf = Buffer.concat([this.buf, chunk]);
    while (this.buf.length >= 2) {
      const first = this.buf[0];
      const second = this.buf[1];
      const opcode = first & 0x0f;
      const masked = Boolean(second & 0x80);
      let len = second & 0x7f;
      let offset = 2;

      if (len === 126) {
        if (this.buf.length < 4) return;
        len = this.buf.readUInt16BE(2);
        offset = 4;
      } else if (len === 127) {
        if (this.buf.length < 10) return;
        len = Number(this.buf.readBigUInt64BE(2));
        offset = 10;
      }

      const maskLen = masked ? 4 : 0;
      if (this.buf.length < offset + maskLen + len) return;

      let payload = this.buf.subarray(offset + maskLen, offset + maskLen + len);
      if (masked) {
        const mask = this.buf.subarray(offset, offset + 4);
        const unmasked = Buffer.alloc(len);
        for (let i = 0; i < len; i++) unmasked[i] = payload[i] ^ mask[i & 3];
        payload = unmasked;
      }
      this.buf = this.buf.subarray(offset + maskLen + len);
      this.onFrame(opcode, payload);
    }
  }
}

function parseHostPort(ipSpec, defaultPort) {
  const idx = ipSpec.lastIndexOf(':');
  if (idx > 0) {
    return { host: ipSpec.slice(0, idx), port: Number(ipSpec.slice(idx + 1)) || defaultPort };
  }
  return { host: ipSpec, port: defaultPort };
}

// ============================================================================
// DRIVER 1: Roku ECP-2 Authenticated WebSocket
// ============================================================================
function deriveRokuAuthKey(raw, shift = 9) {
  return Array.from(raw).map(ch => {
    const v = parseInt(ch, 16);
    return Number.isNaN(v) ? ch : ((15 - v + shift) & 0xf).toString(16).toUpperCase();
  }).join('');
}
const ROKU_AUTH_KEY = deriveRokuAuthKey(ROKU_RAW_KEY, 9);

export function computeEcp2Response(challenge) {
  return crypto.createHash('sha1').update(String(challenge) + ROKU_AUTH_KEY).digest('base64');
}

export function openRokuEcp2Socket(ipSpec, { onAuthenticated, onMessage, onClose }) {
  const { host, port } = parseHostPort(ipSpec, 8060);
  const socket = net.connect({ host, port });
  const wsKey = crypto.randomBytes(16).toString('base64');
  let upgraded = false;
  let authed = false;
  let headerBuf = Buffer.alloc(0);

  const parser = new WsFrameParser((opcode, payload) => {
    if (opcode === 0x08) { socket.end(); return; }
    if (opcode === 0x09) { socket.write(encodeWsFrame(payload, 0x0a, true)); return; }
    if (opcode !== 0x01) return;
    const text = payload.toString('utf8');
    let msg;
    try { msg = JSON.parse(text); } catch { return; }

    if (!authed && msg.notify === 'authenticate' && msg['param-challenge']) {
      const resp = computeEcp2Response(msg['param-challenge']);
      socket.write(encodeWsFrame(JSON.stringify({
        request: 'authenticate',
        'request-id': '0',
        'param-response': resp
      }), 0x01, true));
      return;
    }
    if (!authed && msg.response === 'authenticate') {
      if (String(msg.status) === '200') {
        authed = true;
        onAuthenticated?.();
      } else {
        socket.destroy();
      }
      return;
    }
    if (authed) onMessage?.(text, msg);
  });

  socket.on('connect', () => {
    socket.write([
      'GET /ecp-session HTTP/1.1',
      `Host: ${host}:${port}`,
      'Upgrade: websocket',
      'Connection: Upgrade',
      `Sec-WebSocket-Key: ${wsKey}`,
      'Sec-WebSocket-Version: 13',
      'Sec-WebSocket-Protocol: ecp-2',
      'Sec-WebSocket-Origin: Android',
      '\r\n'
    ].join('\r\n'));
  });

  socket.on('data', chunk => {
    if (!upgraded) {
      headerBuf = Buffer.concat([headerBuf, chunk]);
      const sep = headerBuf.indexOf('\r\n\r\n');
      if (sep === -1) return;
      if (!headerBuf.subarray(0, sep).toString('utf8').startsWith('HTTP/1.1 101')) {
        socket.destroy();
        return;
      }
      upgraded = true;
      const rest = headerBuf.subarray(sep + 4);
      headerBuf = Buffer.alloc(0);
      if (rest.length > 0) parser.push(rest);
      return;
    }
    parser.push(chunk);
  });

  let closed = false;
  const cleanup = () => { if (!closed) { closed = true; onClose?.(); } };
  socket.on('error', cleanup);
  socket.on('close', cleanup);

  return {
    sendJson(objOrStr) {
      if (closed || !upgraded) return;
      const str = typeof objOrStr === 'string' ? objOrStr : JSON.stringify(objOrStr);
      socket.write(encodeWsFrame(str, 0x01, true));
    },
    close() { try { socket.destroy(); } catch {} }
  };
}

// ============================================================================
// DRIVER 2: Amazon Fire TV Native Remote API (:8009 DIAL Wake + :8080 HTTPS)
// ============================================================================
function httpRequestRaw(urlStr, { method = 'GET', headers = {}, body = null, timeoutMs = 3500 } = {}) {
  return new Promise(resolve => {
    try {
      const u = new URL(urlStr);
      const lib = u.protocol === 'https:' ? https : http;
      const payload = body !== null ? (Buffer.isBuffer(body) ? body : Buffer.from(String(body), 'utf8')) : null;
      const req = lib.request(u, {
        method,
        headers: {
          'User-Agent': 'okhttp/4.10.0',
          ...headers,
          ...(payload ? { 'Content-Length': payload.length } : { 'Content-Length': 0 })
        },
        rejectUnauthorized: false,
        timeout: timeoutMs
      }, res => {
        const chunks = [];
        res.on('data', c => chunks.push(c));
        res.on('end', () => {
          const buf = Buffer.concat(chunks);
          resolve({ status: res.statusCode || 0, headers: res.headers, body: buf.toString('utf8'), raw: buf });
        });
      });
      req.on('timeout', () => { req.destroy(); resolve({ status: 0, error: 'timeout', body: '' }); });
      req.on('error', e => resolve({ status: 0, error: e.message, body: '' }));
      if (payload) req.write(payload);
      req.end();
    } catch (e) {
      resolve({ status: 0, error: e.message, body: '' });
    }
  });
}

function resolveFireTvPorts(ipSpec) {
  // Support custom "host:httpsPort:dialPort" in unit tests, defaulting to 8080 & 8009
  const parts = ipSpec.split(':');
  if (parts.length === 3) {
    return { host: parts[0], apiPort: Number(parts[1]), dialPort: Number(parts[2]), proto: 'https' };
  }
  const { host, port } = parseHostPort(ipSpec, 8080);
  return { host, apiPort: port, dialPort: 8009, proto: 'https' };
}

async function wakeFireTvDaemon(ipSpec) {
  const { host, dialPort } = resolveFireTvPorts(ipSpec);
  await httpRequestRaw(`http://${host}:${dialPort}/apps/FireTVRemote`, { method: 'POST', timeoutMs: 2200 });
}

async function fireTvRequest(ipSpec, subPath, { method = 'POST', token = '', body = null } = {}) {
  const { host, apiPort, proto } = resolveFireTvPorts(ipSpec);
  const headers = {
    'X-Api-Key': FIRETV_API_KEY,
    'Content-Type': 'application/json; charset=utf-8'
  };
  if (token) headers['X-Client-Token'] = token;

  let res = await httpRequestRaw(`${proto}://${host}:${apiPort}${subPath}`, { method, headers, body, timeoutMs: 2800 });
  if (res.status === 0) {
    // Service was sleeping -> wake via DIAL :8009 and retry once
    await wakeFireTvDaemon(ipSpec);
    await new Promise(r => setTimeout(r, 900));
    res = await httpRequestRaw(`${proto}://${host}:${apiPort}${subPath}`, { method, headers, body, timeoutMs: 3200 });
  }
  return res;
}

export async function startFireTvPairing(ipSpec, friendlyName = 'Home Remote') {
  await wakeFireTvDaemon(ipSpec);
  await new Promise(r => setTimeout(r, 700));
  const res = await fireTvRequest(ipSpec, '/v1/FireTV/pin/display', {
    method: 'POST',
    body: JSON.stringify({ friendlyName })
  });
  if (res.status >= 200 && res.status < 300) {
    return { ok: true, pinLength: 4 };
  }
  return { ok: false, error: res.error || `Fire TV returned HTTP ${res.status}: ${res.body.slice(0, 100)}` };
}

export async function verifyFireTvPairing(ipSpec, pin) {
  const cleanPin = String(pin || '').trim();
  const res = await fireTvRequest(ipSpec, '/v1/FireTV/pin/verify', {
    method: 'POST',
    body: JSON.stringify({ pin: cleanPin })
  });
  if (res.status >= 200 && res.status < 300) {
    let parsed = {};
    try { parsed = JSON.parse(res.body); } catch {}
    const token = parsed.description || parsed.token || '';
    if (token && token !== 'invalid_pin') {
      const store = loadAuthStore();
      store.firetv[ipSpec] = { token, pairedAt: new Date().toISOString() };
      saveAuthStore(store);
      return { ok: true, token };
    }
  }
  return { ok: false, error: 'Invalid or expired PIN. Check the 4-digit code on the TV.' };
}

const FIRETV_KEY_MAP = {
  Up: 'dpad_up',
  Down: 'dpad_down',
  Left: 'dpad_left',
  Right: 'dpad_right',
  Select: 'select',
  Back: 'back',
  Home: 'home',
  Info: 'menu',
  Power: 'power',
  PowerOn: 'power',
  PowerOff: 'sleep',
  VolumeUp: 'volume_up',
  VolumeDown: 'volume_down',
  VolumeMute: 'mute',
  ChannelUp: 'dpad_up',
  ChannelDown: 'dpad_down',
  Search: 'menu',
  Enter: 'select'
};

const FIRETV_APP_MAP = {
  '12': 'com.netflix.ninja',
  '837': 'com.amazon.firetv.youtube',
  '13': 'com.amazon.firebat',
  '291097': 'com.disney.disneyplus',
  '2285': 'com.hulu.plus',
  '61322': 'com.hbo.hbonow',
  '551012': 'com.apple.atve.amazon.appletv',
  '22297': 'com.spotify.tv.android',
  '13535': 'com.plexapp.android',
  '593099': 'com.peacock.peacockfiretv'
};

const FIRETV_AD_APP_PATTERNS = [
  'tubi', 'pluto', 'com.roku.web.trc', 'therokuchannel', 'crackle', 'fawesome',
  'xite', 'buzzfeed', 'webapp58f7ba22e0b346d9af55652dd3187ba4', 'com.imdb.livingroom',
  'freevee', 'imdb.tv', 'shoptv', 'smithsonia', 'xumo', 'stirr', 'filmrise',
  'localnow', 'haystack', 'redbox', 'plex.free'
];

const FIRETV_AD_NAME_PATTERNS = [
  'watch free', 'free movies', 'free tv', 'live shopping', 'what to watch',
  'tubi', 'pluto tv', 'crackle', 'fawesome', 'freevee', 'roku channel', 'xumo', 'buzzfeed', 'xite'
];

const FIRETV_CLEAN_NAMES = {
  'com.amazon.firetv.youtube': 'YouTube',
  'com.netflix.ninja': 'Netflix',
  'com.amazon.firebat': 'Prime Video',
  'com.amazon.avod': 'Prime Video',
  'com.amazon.avod.thirdpartyclient': 'Prime Video',
  'com.peacock.peacockfiretv': 'Peacock TV',
  'com.amazon.cloud9': 'Silk',
  'com.nordvpn.android': 'Nord VPN',
  'com.disney.disneyplus': 'Disney+',
  'com.hbo.hbonow': 'HBO Max',
  'com.wbd.stream': 'HBO Max',
  'com.hulu.plus': 'Hulu',
  'com.dazn': 'DAZN',
  'com.sling': 'Sling TV',
  'com.plexapp.android': 'Plex',
  'com.amazon.bueller.music': 'Amazon Music',
  'com.pandora.android.gtv': 'Pandora',
  'tunein.player': 'TuneIn',
  'com.ionitech.airscreen': 'AirScreen',
  'com.esaba.downloader': 'Downloader',
  'com.estrongs.android.pop': 'File Explorer',
  'com.amazon.bueller.photos': 'Amazon Photos',
  'com.amazon.spiderpork': 'Amazon Luna'
};

const FIRETV_APP_ORDER = {
  'com.amazon.firetv.youtube': 0,
  'com.netflix.ninja': 1,
  'com.amazon.firebat': 2,
  'com.amazon.avod': 2,
  'com.peacock.peacockfiretv': 3,
  'com.amazon.cloud9': 4,
  'com.nordvpn.android': 5,
  'com.disney.disneyplus': 10,
  'com.hbo.hbonow': 11,
  'com.wbd.stream': 11,
  'com.hulu.plus': 12,
  'com.dazn': 13,
  'com.sling': 14,
  'com.plexapp.android': 15,
  'com.amazon.bueller.music': 20,
  'com.pandora.android.gtv': 21,
  'tunein.player': 22,
  'com.ionitech.airscreen': 30,
  'com.esaba.downloader': 31,
  'com.estrongs.android.pop': 32,
  'com.amazon.bueller.photos': 33,
  'com.amazon.spiderpork': 34
};

export function curateFireTvApps(rawApps) {
  const seen = new Set();
  const out = [];
  let hasPrime = false;
  for (const a of (rawApps || [])) {
    const id = String(a.appId || a.packageName || a.id || '').trim();
    const rawName = String(a.name || a.title || '').trim();
    if (!id || !rawName || seen.has(id)) continue;
    const lid = id.toLowerCase();
    const lname = rawName.toLowerCase();
    if (FIRETV_AD_APP_PATTERNS.some(p => lid.includes(p))) continue;
    if (FIRETV_AD_NAME_PATTERNS.some(p => lname.includes(p))) continue;
    seen.add(id);
    let name = FIRETV_CLEAN_NAMES[id] || rawName;
    if (!FIRETV_CLEAN_NAMES[id]) {
      for (const sep of [': ', ' - ', ' | ', ' – ']) {
        const idx = name.indexOf(sep);
        if (idx > 1) name = name.slice(0, idx).trim();
      }
      name = name.replace(/\s+for\s+(Fire\s*TV|TV)$/i, '').trim() || rawName;
    }
    if (name.toLowerCase() === 'prime video') hasPrime = true;
    const icon = a.icon || a.iconArtSmallUri || a.iconArtUrl || a.iconUrl || a.artUrl || '';
    out.push({ id, name, icon });
  }
  if (!hasPrime) {
    out.push({ id: 'com.amazon.firebat', name: 'Prime Video', icon: '' });
  }
  out.sort((x, y) => {
    const px = FIRETV_APP_ORDER[x.id] ?? 100;
    const py = FIRETV_APP_ORDER[y.id] ?? 100;
    if (px !== py) return px - py;
    return x.name.localeCompare(y.name);
  });
  return out;
}

async function executeFireTvCommand(ipSpec, cmd) {
  const store = loadAuthStore();
  const token = store.firetv[ipSpec]?.token || '';
  if (!token) return { status: 401, needsPairing: true };

  if (cmd.action === 'key') {
    const k = cmd.key;
    // Media playback controls
    if (k === 'Play') {
      let r = await fireTvRequest(ipSpec, '/v1/media?action=playpause', { method: 'POST', token });
      if (r.status >= 400 || r.status === 0) {
        r = await fireTvRequest(ipSpec, '/v1/FireTV?action=play_pause', { method: 'POST', token });
      }
      return { status: r.status || 502, needsPairing: r.status === 401 || r.status === 403 };
    }
    if (k === 'Rev' || k === 'InstantReplay') {
      const r = await fireTvRequest(ipSpec, '/v1/FireTV?action=rewind', { method: 'POST', token });
      return { status: r.status || 502, needsPairing: r.status === 401 || r.status === 403 };
    }
    if (k === 'Fwd') {
      const r = await fireTvRequest(ipSpec, '/v1/FireTV?action=fast_forward', { method: 'POST', token });
      return { status: r.status || 502, needsPairing: r.status === 401 || r.status === 403 };
    }
    const mapped = FIRETV_KEY_MAP[k] || k.toLowerCase();
    const r = await fireTvRequest(ipSpec, `/v1/FireTV?action=${encodeURIComponent(mapped)}`, { method: 'POST', token });
    return { status: r.status || 502, needsPairing: r.status === 401 || r.status === 403 };
  }

  if (cmd.action === 'text') {
    let r = await fireTvRequest(ipSpec, '/v1/FireTV/keyboard', {
      method: 'POST',
      token,
      body: JSON.stringify({ text: String(cmd.text || '') })
    });
    if (r.status === 404) {
      r = await fireTvRequest(ipSpec, '/v1/FireTV/text', {
        method: 'POST',
        token,
        body: JSON.stringify({ text: String(cmd.text || '') })
      });
    }
    return { status: r.status || 502, needsPairing: r.status === 401 || r.status === 403 };
  }

  if (cmd.action === 'launch') {
    const pkg = FIRETV_APP_MAP[cmd.appId] || cmd.appId;
    if (pkg === 'com.amazon.firebat' || pkg === 'com.amazon.avod') {
      let r = await fireTvRequest(ipSpec, '/v1/FireTV/app/com.amazon.firebat', { method: 'POST', token });
      if (r.status === 0 || r.status >= 400) {
        r = await fireTvRequest(ipSpec, '/v1/FireTV/app/com.amazon.avod', { method: 'POST', token });
      }
      if (r.status === 0 || r.status >= 400) {
        r = await fireTvRequest(ipSpec, '/v1/FireTV/app/com.amazon.avod.thirdpartyclient', { method: 'POST', token });
      }
      return { status: r.status || 502, needsPairing: r.status === 401 || r.status === 403 };
    }
    let r = await fireTvRequest(ipSpec, `/v1/FireTV/app/${encodeURIComponent(pkg)}`, { method: 'POST', token });
    if (r.status === 404) {
      r = await fireTvRequest(ipSpec, `/v1/FireTV/apps/${encodeURIComponent(pkg)}`, { method: 'POST', token });
    }
    return { status: r.status || 502, needsPairing: r.status === 401 || r.status === 403 };
  }

  if (cmd.action === 'query-apps') {
    const r = await fireTvRequest(ipSpec, '/v1/FireTV/appsV2', { method: 'GET', token });
    if (r.status >= 200 && r.status < 300) {
      try {
        const list = JSON.parse(r.body);
        const arr = Array.isArray(list) ? list : (Array.isArray(list.apps) ? list.apps : []);
        const apps = curateFireTvApps(arr);
        return { status: 200, apps };
      } catch {}
    }
    return { status: r.status || 502, apps: [], needsPairing: r.status === 401 || r.status === 403 };
  }

  return { status: 400 };
}

// ============================================================================
// DRIVER 3: Android TV / Google TV Remote Protocol v2 (:6467 Pair + :6466 mTLS)
// ============================================================================
export function encodeVarint(num) {
  const out = [];
  let v = num >>> 0;
  while (v >= 0x80) { out.push((v & 0x7f) | 0x80); v >>>= 7; }
  out.push(v);
  return Buffer.from(out);
}

export function decodeVarint(buf, offset = 0) {
  let val = 0;
  let shift = 0;
  let idx = offset;
  while (idx < buf.length) {
    const b = buf[idx++];
    val += (b & 0x7f) * (2 ** shift);
    if ((b & 0x80) === 0) return { value: val, nextOffset: idx };
    shift += 7;
    if (shift > 49) throw new Error('Varint overflow');
  }
  return null;
}

const pbVarint = (field, val) => Buffer.concat([encodeVarint((field << 3) | 0), encodeVarint(val)]);
const pbBytes = (field, data) => {
  const b = Buffer.isBuffer(data) ? data : Buffer.from(String(data), 'utf8');
  return Buffer.concat([encodeVarint((field << 3) | 2), encodeVarint(b.length), b]);
};
const pbFrame = msg => Buffer.concat([encodeVarint(msg.length), msg]);

export function parsePbFields(buf) {
  const fields = [];
  let offset = 0;
  while (offset < buf.length) {
    const tagInfo = decodeVarint(buf, offset);
    if (!tagInfo) break;
    offset = tagInfo.nextOffset;
    const fieldNo = tagInfo.value >>> 3;
    const wireType = tagInfo.value & 0x07;
    if (wireType === 0) {
      const v = decodeVarint(buf, offset);
      if (!v) break;
      offset = v.nextOffset;
      fields.push({ fieldNo, wireType, value: v.value });
    } else if (wireType === 2) {
      const lenInfo = decodeVarint(buf, offset);
      if (!lenInfo || offset + lenInfo.nextOffset - offset + lenInfo.value > buf.length + lenInfo.nextOffset) break;
      const start = lenInfo.nextOffset;
      const end = start + lenInfo.value;
      if (end > buf.length) break;
      fields.push({ fieldNo, wireType, value: buf.subarray(start, end) });
      offset = end;
    } else if (wireType === 5) {
      offset += 4;
    } else if (wireType === 1) {
      offset += 8;
    } else {
      break;
    }
  }
  return fields;
}

export class VarintStreamReader {
  constructor(onPacket) {
    this.buf = Buffer.alloc(0);
    this.onPacket = onPacket;
  }
  push(chunk) {
    this.buf = Buffer.concat([this.buf, chunk]);
    while (this.buf.length > 0) {
      const lenInfo = decodeVarint(this.buf, 0);
      if (!lenInfo) return;
      const total = lenInfo.nextOffset + lenInfo.value;
      if (this.buf.length < total) return;
      const pkt = this.buf.subarray(lenInfo.nextOffset, total);
      this.buf = this.buf.subarray(total);
      this.onPacket(pkt);
    }
  }
}

function resolveAtvPorts(ipSpec) {
  const parts = ipSpec.split(':');
  if (parts.length === 3) {
    return { host: parts[0], controlPort: Number(parts[1]), pairPort: Number(parts[2]) };
  }
  const { host, port } = parseHostPort(ipSpec, 6466);
  return { host, controlPort: port, pairPort: 6467 };
}

export function computeAtvPairingSecret(clientCertPem, serverX509, hexPin) {
  const cleanPin = String(hexPin || '').trim().replace(/\s+/g, '').toUpperCase();
  if (!/^[0-9A-F]{6}$/.test(cleanPin)) {
    throw new Error('PIN must be 6 hexadecimal characters (0-9, A-F).');
  }
  const clientJwk = crypto.createPublicKey(clientCertPem).export({ format: 'jwk' });
  const serverJwk = serverX509.publicKey.export({ format: 'jwk' });

  const clientMod = Buffer.from(clientJwk.n, 'base64url');
  const clientExp = Buffer.from(clientJwk.e, 'base64url');
  const serverMod = Buffer.from(serverJwk.n, 'base64url');
  const serverExp = Buffer.from(serverJwk.e, 'base64url');
  const codeSuffix = Buffer.from(cleanPin.slice(2), 'hex');

  const hash = crypto.createHash('sha256')
    .update(clientMod)
    .update(clientExp)
    .update(serverMod)
    .update(serverExp)
    .update(codeSuffix)
    .digest();

  const expectedPrefix = parseInt(cleanPin.slice(0, 2), 16);
  if (hash[0] !== expectedPrefix) {
    throw new Error('PIN checksum mismatch — double-check the 6-character code on screen.');
  }
  return hash;
}

// Active in-flight pairing sockets keyed by ipSpec
const activeAtvPairings = new Map();

export function startAtvPairing(ipSpec, clientName = 'Home Remote') {
  const prev = activeAtvPairings.get(ipSpec);
  if (prev) { try { prev.sock.destroy(); } catch {} activeAtvPairings.delete(ipSpec); }

  const creds = getAtvClientCredentials();
  const { host, pairPort } = resolveAtvPorts(ipSpec);

  return new Promise(resolve => {
    let settled = false;
    const finish = res => {
      if (settled) return;
      settled = true;
      resolve(res);
    };

    const sock = tls.connect({
      host,
      port: pairPort,
      cert: creds.cert,
      key: creds.key,
      rejectUnauthorized: false
    }, () => {
      // Step 1: Send PairingRequest (field 10)
      const reqInner = Buffer.concat([pbBytes(1, 'androidtvremote2'), pbBytes(2, clientName)]);
      sock.write(pbFrame(Buffer.concat([pbVarint(1, 2), pbVarint(2, 200), pbBytes(10, reqInner)])));
    });

    let sentOption = false;
    let sentConfig = false;

    const reader = new VarintStreamReader(pkt => {
      const fields = parsePbFields(pkt);
      const status = fields.find(f => f.fieldNo === 2)?.value || 0;
      const hasField = no => fields.some(f => f.fieldNo === no);

      if (status !== 200) {
        sock.destroy();
        activeAtvPairings.delete(ipSpec);
        finish({ ok: false, error: `Android TV pairing status ${status}` });
        return;
      }

      if (hasField(11) && !sentOption) {
        // Received pairing_request_ack (11) -> send pairing_option (20)
        sentOption = true;
        const enc = Buffer.concat([pbVarint(1, 3), pbVarint(2, 6)]); // HEXADECIMAL (3), length 6
        const opt = Buffer.concat([pbBytes(1, enc), pbVarint(3, 1)]); // ROLE_INPUT (1)
        sock.write(pbFrame(Buffer.concat([pbVarint(1, 2), pbVarint(2, 200), pbBytes(20, opt)])));
        return;
      }

      if (hasField(20) && !sentConfig) {
        // Received server pairing_option (20) -> send pairing_configuration (30) to display PIN!
        sentConfig = true;
        const enc = Buffer.concat([pbVarint(1, 3), pbVarint(2, 6)]);
        const cfg = Buffer.concat([pbBytes(1, enc), pbVarint(2, 1)]);
        sock.write(pbFrame(Buffer.concat([pbVarint(1, 2), pbVarint(2, 200), pbBytes(30, cfg)])));
        return;
      }

      if (hasField(31)) {
        // Received pairing_configuration_ack (31) -> 6-char hex PIN is now displayed on TV!
        const session = {
          sock,
          creds,
          peerCert: sock.getPeerX509Certificate(),
          onSecretAck: null
        };
        activeAtvPairings.set(ipSpec, session);
        finish({ ok: true, pinLength: 6 });
        return;
      }

      if (hasField(41)) {
        // Received pairing_secret_ack (41)!
        const sess = activeAtvPairings.get(ipSpec);
        sess?.onSecretAck?.({ ok: true });
      }
    });

    sock.on('data', c => reader.push(c));
    sock.on('error', e => {
      const sess = activeAtvPairings.get(ipSpec);
      activeAtvPairings.delete(ipSpec);
      sess?.onSecretAck?.({ ok: false, error: e.message });
      finish({ ok: false, error: e.message });
    });
    sock.on('close', () => {
      const sess = activeAtvPairings.get(ipSpec);
      activeAtvPairings.delete(ipSpec);
      sess?.onSecretAck?.({ ok: false, error: 'Pairing connection closed by device.' });
      finish({ ok: false, error: 'Connection closed before PIN prompt.' });
    });

    setTimeout(() => finish({ ok: false, error: 'Timed out connecting to Android TV pairing port.' }), 6000);
  });
}

export function verifyAtvPairing(ipSpec, pin) {
  const sess = activeAtvPairings.get(ipSpec);
  if (!sess) {
    return Promise.resolve({ ok: false, error: 'No active pairing session. Tap "Show PIN on TV" again.' });
  }
  let secret;
  try {
    secret = computeAtvPairingSecret(sess.creds.cert, sess.peerCert, pin);
  } catch (e) {
    return Promise.resolve({ ok: false, error: e.message });
  }

  return new Promise(resolve => {
    const timer = setTimeout(() => {
      resolve({ ok: false, error: 'Timed out verifying PIN.' });
    }, 5000);

    sess.onSecretAck = res => {
      clearTimeout(timer);
      activeAtvPairings.delete(ipSpec);
      try { sess.sock.end(); } catch {}
      if (res.ok) {
        const store = loadAuthStore();
        store.androidtv[ipSpec] = { paired: true, pairedAt: new Date().toISOString() };
        saveAuthStore(store);
        // Connect persistent control socket right away
        getOrCreateAtvControlSession(ipSpec);
      }
      resolve(res);
    };

    const secretInner = pbBytes(1, secret);
    sess.sock.write(pbFrame(Buffer.concat([pbVarint(1, 2), pbVarint(2, 200), pbBytes(40, secretInner)])));
  });
}

const ATV_KEYCODES = {
  Up: 19,
  Down: 20,
  Left: 21,
  Right: 22,
  Select: 23,
  Back: 4,
  Home: 3,
  Info: 82,        // KEYCODE_MENU
  Power: 26,       // KEYCODE_POWER
  PowerOn: 224,    // KEYCODE_WAKEUP
  PowerOff: 223,   // KEYCODE_SLEEP
  VolumeUp: 24,
  VolumeDown: 25,
  VolumeMute: 91,
  ChannelUp: 166,
  ChannelDown: 167,
  Play: 85,
  Rev: 89,
  Fwd: 90,
  InstantReplay: 89,
  Search: 84,
  Backspace: 67,
  Enter: 66,
  InputTuner: 178,
  InputHDMI1: 243,
  InputHDMI2: 244,
  InputHDMI3: 245,
  InputHDMI4: 246,
  InputAV1: 178
};

const ATV_CHAR_KEYCODES = {
  ' ': 62, ',': 55, '.': 56, '-': 69, '=': 70, '[': 71, ']': 72,
  '\\': 73, ';': 74, "'": 75, '/': 76, '@': 77, '+': 81, '`': 68
};

const ATV_APP_LINKS = {
  '12': 'https://www.netflix.com/title',
  '837': 'https://www.youtube.com',
  '13': 'https://app.primevideo.com',
  '291097': 'https://www.disneyplus.com',
  '2285': 'https://www.hulu.com',
  '61322': 'https://play.max.com',
  '551012': 'https://tv.apple.com',
  '22297': 'https://open.spotify.com',
  '13535': 'plex://',
  '593099': 'https://www.peacocktv.com',
  '41468': 'https://tubitv.com'
};

const ATV_PACKAGE_NAMES = {
  'com.netflix.ninja': 'Netflix',
  'com.google.android.youtube.tv': 'YouTube',
  'com.amazon.amazonvideo.livingroom': 'Prime Video',
  'com.disney.disneyplus': 'Disney+',
  'com.hulu.livingroomplus': 'Hulu',
  'com.wbd.stream': 'Max',
  'com.apple.atve.androidtv.appletv': 'Apple TV',
  'com.spotify.tv.android': 'Spotify',
  'com.plexapp.android': 'Plex',
  'com.peacocktv.peacockandroid': 'Peacock',
  'com.google.android.tvlauncher': 'Home',
  'com.verizon.launcher': 'Home'
};

const atvControlSessions = new Map();

function getOrCreateAtvControlSession(ipSpec) {
  const existing = atvControlSessions.get(ipSpec);
  if (existing && !existing.closed) return existing;

  const creds = getAtvClientCredentials();
  const { host, controlPort } = resolveAtvPorts(ipSpec);

  const session = {
    ipSpec,
    ready: false,
    closed: false,
    needsPairing: false,
    powerOn: true,
    activeApp: 'Ready',
    queue: [],
    listeners: new Set(),
    sock: null
  };
  atvControlSessions.set(ipSpec, session);

  const notifyListeners = ev => {
    for (const fn of session.listeners) {
      try { fn(ev); } catch {}
    }
  };

  const sock = tls.connect({
    host,
    port: controlPort,
    cert: creds.cert,
    key: creds.key,
    rejectUnauthorized: false
  }, () => {
    if (!sock.authorized && false) { /* self-signed TV cert expected */ }
  });
  session.sock = sock;

  const markReady = () => {
    if (session.ready) return;
    session.ready = true;
    while (session.queue.length > 0) {
      sock.write(pbFrame(session.queue.shift()));
    }
    notifyListeners({ type: 'ready', activeApp: session.activeApp, powerOn: session.powerOn });
  };

  const reader = new VarintStreamReader(pkt => {
    const fields = parsePbFields(pkt);
    for (const f of fields) {
      if (f.fieldNo === 1) {
        // remote_configure -> reply with client RemoteConfigure
        const devInfo = Buffer.concat([
          pbBytes(1, 'Home Remote'),
          pbBytes(2, 'Apple'),
          pbVarint(3, 1),
          pbBytes(4, '1'),
          pbBytes(5, 'atvremote'),
          pbBytes(6, '1.0.0')
        ]);
        const cfg = Buffer.concat([pbVarint(1, 622), pbBytes(2, devInfo)]);
        sock.write(pbFrame(pbBytes(1, cfg)));
      } else if (f.fieldNo === 2) {
        // remote_set_active -> reply active(1)=622 & mark session ready!
        sock.write(pbFrame(pbBytes(2, pbVarint(1, 622))));
        markReady();
      } else if (f.fieldNo === 3) {
        // remote_error -> often indicates unpaired certificate
        markReady();
      } else if (f.fieldNo === 8 && Buffer.isBuffer(f.value)) {
        // remote_ping_request -> reply remote_ping_response(9) with same val1(1)
        const pingVal = parsePbFields(f.value).find(x => x.fieldNo === 1)?.value || 0;
        sock.write(pbFrame(pbBytes(9, pbVarint(1, pingVal))));
      } else if (f.fieldNo === 20 && Buffer.isBuffer(f.value)) {
        // remote_ime_key_inject -> app_info(1) -> app_package(1)
        const appInfo = parsePbFields(f.value).find(x => x.fieldNo === 1)?.value;
        if (Buffer.isBuffer(appInfo)) {
          const pkgBuf = parsePbFields(appInfo).find(x => x.fieldNo === 1)?.value;
          if (Buffer.isBuffer(pkgBuf)) {
            const pkg = pkgBuf.toString('utf8');
            session.activeApp = ATV_PACKAGE_NAMES[pkg] || pkg.split('.').pop() || 'Online';
            notifyListeners({ type: 'state', activeApp: session.activeApp, powerOn: session.powerOn });
          }
        }
        markReady();
      } else if (f.fieldNo === 40 && Buffer.isBuffer(f.value)) {
        // remote_start -> started(1): bool
        const started = parsePbFields(f.value).find(x => x.fieldNo === 1)?.value;
        session.powerOn = Boolean(started);
        markReady();
        notifyListeners({ type: 'state', activeApp: session.activeApp, powerOn: session.powerOn });
      }
    }
  });

  sock.on('data', c => reader.push(c));
  sock.on('error', e => {
    session.closed = true;
    atvControlSessions.delete(ipSpec);
    if (/alert|certificate|handshake|reset/i.test(e.message)) {
      session.needsPairing = true;
      notifyListeners({ type: 'pairing-required' });
    } else {
      notifyListeners({ type: 'closed', error: e.message });
    }
  });
  sock.on('close', () => {
    const wasReady = session.ready;
    session.closed = true;
    atvControlSessions.delete(ipSpec);
    if (!wasReady) {
      session.needsPairing = true;
      notifyListeners({ type: 'pairing-required' });
    } else {
      notifyListeners({ type: 'closed' });
    }
  });

  session.sendKeyCode = keyCode => {
    const inject = Buffer.concat([pbVarint(1, keyCode), pbVarint(2, 3)]); // direction=3 (SHORT)
    const msg = pbBytes(10, inject);
    if (session.ready && !session.closed) sock.write(pbFrame(msg));
    else session.queue.push(msg);
  };

  session.sendAppLink = url => {
    const launch = pbBytes(1, url);
    const msg = pbBytes(90, launch);
    if (session.ready && !session.closed) sock.write(pbFrame(msg));
    else session.queue.push(msg);
  };

  return session;
}

function charToAtvKeyCode(ch) {
  const upper = ch.toUpperCase();
  if (upper >= 'A' && upper <= 'Z') return 29 + (upper.charCodeAt(0) - 65);
  if (upper >= '0' && upper <= '9') return 7 + (upper.charCodeAt(0) - 48);
  return ATV_CHAR_KEYCODES[ch] || null;
}

// ============================================================================
// LAN Auto-Discovery (/api/discover): Finds Roku, Fire TV, and Android TV!
// ============================================================================
async function discoverLanDevices() {
  const ifaces = os.networkInterfaces();
  let hostIp = '';
  for (const list of Object.values(ifaces)) {
    for (const info of list || []) {
      if (info.family === 'IPv4' && !info.internal && info.address.startsWith('192.168.')) {
        hostIp = info.address;
        break;
      }
    }
    if (hostIp) break;
  }
  if (!hostIp) return [];
  const prefix = hostIp.split('.').slice(0, 3).join('.');

  // Run 1.6s SSDP multicast + fast port check on 8060 (Roku), 60000/8009 (Fire TV), 6466 (Android TV)
  const ssdpLocations = new Map();
  await new Promise(resolve => {
    const sock = dgram.createSocket({ type: 'udp4', reuseAddr: true });
    sock.on('message', (msg, rinfo) => {
      const m = msg.toString('utf8').match(/^LOCATION:\s*(.+)$/im);
      if (m) ssdpLocations.set(rinfo.address, m[1].trim());
    });
    sock.on('error', () => {});
    sock.bind(0, hostIp, () => {
      for (const st of ['urn:dial-multiscreen-org:service:dial:1', 'roku:ecp', 'ssdp:all']) {
        const pkt = Buffer.from(`M-SEARCH * HTTP/1.1\r\nHOST: 239.255.255.250:1900\r\nMAN: "ssdp:discover"\r\nMX: 1\r\nST: ${st}\r\n\r\n`);
        try { sock.send(pkt, 1900, '239.255.255.250'); } catch {}
      }
    });
    setTimeout(() => { try { sock.close(); } catch {} resolve(); }, 1600);
  });

  function tcpProbe(ip, port, ms = 450) {
    return new Promise(res => {
      const s = new net.Socket();
      let done = false;
      const fin = ok => { if (!done) { done = true; s.destroy(); res(ok); } };
      s.setTimeout(ms);
      s.on('connect', () => fin(true));
      s.on('timeout', () => fin(false));
      s.on('error', () => fin(false));
      s.connect(port, ip);
    });
  }

  const hits = new Map();
  const ips = Array.from({ length: 254 }, (_, i) => `${prefix}.${i + 1}`);
  let cursor = 0;
  await Promise.all(Array.from({ length: 64 }, async () => {
    while (cursor < ips.length) {
      const ip = ips[cursor++];
      const [isRoku, isAtv, isFtv] = await Promise.all([
        tcpProbe(ip, 8060),
        tcpProbe(ip, 6466),
        tcpProbe(ip, 60000)
      ]);
      if (isRoku) hits.set(ip, 'roku');
      else if (isAtv) hits.set(ip, 'androidtv');
      else if (isFtv) hits.set(ip, 'firetv');
    }
  }));

  const discovered = [];
  for (const [ip, type] of hits.entries()) {
    let name = '';
    if (type === 'roku') {
      const r = await httpRequestRaw(`http://${ip}:8060/query/device-info`, { timeoutMs: 1200 });
      const m = r.body.match(/<user-device-name>([^<]+)<\/user-device-name>/i)
        || r.body.match(/<friendly-device-name>([^<]+)<\/friendly-device-name>/i)
        || r.body.match(/<model-name>([^<]+)<\/model-name>/i);
      name = m ? m[1].replace(/&quot;/g, '"').trim() : `Roku TV (${ip})`;
    } else if (type === 'firetv') {
      const url = ssdpLocations.get(ip) || `http://${ip}:60000/dd.xml`;
      const r = await httpRequestRaw(url, { timeoutMs: 1200 });
      const m = r.body.match(/<friendlyName>([^<]+)<\/friendlyName>/i);
      name = m ? m[1].trim() : `Fire TV (${ip})`;
    } else if (type === 'androidtv') {
      const url = ssdpLocations.get(ip) || `http://${ip}:8008/ssdp/device-desc.xml`;
      const r = await httpRequestRaw(url, { timeoutMs: 1200 });
      const m = r.body.match(/<friendlyName>([^<]+)<\/friendlyName>/i);
      name = m ? m[1].trim() : `Android TV (${ip})`;
    }
    discovered.push({ ip, name, type });
  }
  return discovered;
}

// ============================================================================
// Unified HTTP + WebSocket Server
// ============================================================================
const MIME = {
  '.html': 'text/html; charset=utf-8',
  '.js': 'text/javascript; charset=utf-8',
  '.mjs': 'text/javascript; charset=utf-8',
  '.webmanifest': 'application/manifest+json',
  '.svg': 'image/svg+xml',
  '.png': 'image/png'
};

function readJsonBody(req) {
  return new Promise(resolve => {
    let raw = '';
    req.setEncoding('utf8');
    req.on('data', c => { if (raw.length < 32768) raw += c; });
    req.on('end', () => {
      try { resolve(raw ? JSON.parse(raw) : {}); } catch { resolve({}); }
    });
  });
}

function sendJsonRes(res, status, obj) {
  res.writeHead(status, { 'content-type': 'application/json; charset=utf-8' });
  res.end(JSON.stringify(obj));
}

export function createBridgeServer() {
  const server = http.createServer(async (req, res) => {
    res.setHeader('Access-Control-Allow-Origin', '*');
    res.setHeader('Access-Control-Allow-Methods', 'GET, POST, OPTIONS');
    res.setHeader('Access-Control-Allow-Headers', 'Content-Type');
    // Allow Private Network Access (PNA) preflight from public HTTP/HTTPS origins to LAN bridge
    res.setHeader('Access-Control-Allow-Private-Network', 'true');
    if (req.method === 'OPTIONS') {
      res.writeHead(204);
      res.end();
      return;
    }

    const u = new URL(req.url, 'http://localhost');

    if (u.pathname === '/api/devices' || u.pathname === '/api/health') {
      const store = loadAuthStore();
      sendJsonRes(res, 200, {
        ok: true,
        ecp2Bridge: true,
        universalBridge: true,
        pairedFireTv: Object.keys(store.firetv),
        pairedAndroidTv: Object.keys(store.androidtv)
      });
      return;
    }

    if (u.pathname === '/api/discover') {
      const devices = await discoverLanDevices();
      sendJsonRes(res, 200, { ok: true, devices });
      return;
    }

    // Pairing endpoints for Fire TV (4-digit PIN) & Android TV (6-char hex PIN)
    if (u.pathname === '/api/pair/start' && req.method === 'POST') {
      const body = await readJsonBody(req);
      const { ip, type } = body;
      if (!ip || !type) return sendJsonRes(res, 400, { ok: false, error: 'Missing ip or type' });
      if (type === 'firetv') {
        const out = await startFireTvPairing(ip, 'Home Remote');
        return sendJsonRes(res, out.ok ? 200 : 502, out);
      }
      if (type === 'androidtv') {
        const out = await startAtvPairing(ip, 'Home Remote');
        return sendJsonRes(res, out.ok ? 200 : 502, out);
      }
      return sendJsonRes(res, 400, { ok: false, error: 'Pairing not required for Roku' });
    }

    if (u.pathname === '/api/pair/verify' && req.method === 'POST') {
      const body = await readJsonBody(req);
      const { ip, type, pin } = body;
      if (!ip || !type || !pin) return sendJsonRes(res, 400, { ok: false, error: 'Missing ip, type, or pin' });
      if (type === 'firetv') {
        const out = await verifyFireTvPairing(ip, pin);
        return sendJsonRes(res, out.ok ? 200 : 400, out);
      }
      if (type === 'androidtv') {
        const out = await verifyAtvPairing(ip, pin);
        return sendJsonRes(res, out.ok ? 200 : 400, out);
      }
      return sendJsonRes(res, 400, { ok: false, error: 'Unsupported device type' });
    }

    // Unified HTTP Command Fallback (/api/command)
    if (u.pathname === '/api/command' && req.method === 'POST') {
      const body = await readJsonBody(req);
      const { ip, type } = body;
      if (type === 'firetv') {
        const out = await executeFireTvCommand(ip, body);
        return sendJsonRes(res, out.needsPairing ? 401 : 200, out);
      }
      if (type === 'androidtv') {
        const store = loadAuthStore();
        if (!store.androidtv[ip]?.paired) {
          return sendJsonRes(res, 401, { needsPairing: true });
        }
        const sess = getOrCreateAtvControlSession(ip);
        if (body.action === 'key') {
          const code = ATV_KEYCODES[body.key];
          if (code) sess.sendKeyCode(code);
        } else if (body.action === 'char') {
          const code = charToAtvKeyCode(body.char || '');
          if (code) sess.sendKeyCode(code);
        } else if (body.action === 'launch') {
          const link = ATV_APP_LINKS[body.appId] || body.appId;
          if (link) sess.sendAppLink(link);
        }
        return sendJsonRes(res, 200, { ok: true });
      }
      return sendJsonRes(res, 400, { ok: false });
    }

    // Legacy / Roku HTTP-to-ECP-2 one-shot endpoint
    if (u.pathname === '/api/ecp') {
      const ip = u.searchParams.get('ip') || '';
      const ecpPath = u.searchParams.get('path') || '';
      if (!ip || !ecpPath) {
        res.writeHead(400); res.end('Missing ip or path'); return;
      }
      let payload = null;
      if (ecpPath.startsWith('/keypress/')) {
        payload = { request: 'key-press', 'request-id': '1', 'param-key': ecpPath.slice('/keypress/'.length) };
      } else if (ecpPath.startsWith('/launch/')) {
        payload = { request: 'launch', 'request-id': '1', 'param-channel-id': ecpPath.slice('/launch/'.length) };
      } else if (ecpPath === '/query/device-info') {
        payload = { request: 'query-device-info', 'request-id': '1' };
      } else if (ecpPath === '/query/apps') {
        payload = { request: 'query-apps', 'request-id': '1' };
      } else if (ecpPath === '/query/active-app') {
        payload = { request: 'query-active-app', 'request-id': '1' };
      }
      if (!payload) { res.writeHead(400); res.end('Unsupported path'); return; }

      let done = false;
      const timer = setTimeout(() => {
        if (!done) { done = true; roku.close(); res.writeHead(504); res.end('Timeout'); }
      }, 3500);
      const roku = openRokuEcp2Socket(ip, {
        onAuthenticated() { roku.sendJson(payload); },
        onMessage(_raw, msg) {
          if (done || String(msg['response-id']) !== '1') return;
          done = true; clearTimeout(timer); roku.close();
          const body = msg['content-data'] ? Buffer.from(msg['content-data'], 'base64') : Buffer.alloc(0);
          res.writeHead(Number(msg.status) || 200, { 'content-type': msg['content-type'] || 'text/plain' });
          res.end(body);
        },
        onClose() {
          if (!done) { done = true; clearTimeout(timer); res.writeHead(502); res.end('Closed'); }
        }
      });
      return;
    }

    // Serve static PWA files
    const rel = u.pathname === '/' ? 'index.html' : u.pathname.slice(1);
    const filePath = path.resolve(__dirname, rel);
    if (!filePath.startsWith(__dirname) || !fs.existsSync(filePath) || fs.statSync(filePath).isDirectory()) {
      res.writeHead(404, { 'content-type': 'text/plain' });
      res.end('Not found');
      return;
    }
    const ext = path.extname(filePath);
    res.writeHead(200, { 'content-type': MIME[ext] || 'application/octet-stream' });
    res.end(fs.readFileSync(filePath));
  });

  // Duplex WebSockets:
  // 1. /api/ecp-ws?ip=...            -> Roku ECP-2 Relay
  // 2. /api/device-ws?ip=...&type=.. -> Unified Fire TV & Android TV Low-Latency Session
  server.on('upgrade', (req, clientSocket, head) => {
    clientSocket.on('error', () => {});
    const u = new URL(req.url, 'http://localhost');
    const ip = u.searchParams.get('ip') || '';
    const key = req.headers['sec-websocket-key'];
    if (!ip || !key || (u.pathname !== '/api/ecp-ws' && u.pathname !== '/api/device-ws')) {
      clientSocket.destroy();
      return;
    }

    const accept = crypto.createHash('sha1').update(key + WS_GUID).digest('base64');
    clientSocket.write([
      'HTTP/1.1 101 Switching Protocols',
      'Upgrade: websocket',
      'Connection: Upgrade',
      `Sec-WebSocket-Accept: ${accept}`,
      '\r\n'
    ].join('\r\n'));

    const sendClient = obj => {
      if (!clientSocket.destroyed) {
        clientSocket.write(encodeWsFrame(typeof obj === 'string' ? obj : JSON.stringify(obj), 0x01, false));
      }
    };

    // Route A: Roku ECP-2 Relay
    if (u.pathname === '/api/ecp-ws' || u.searchParams.get('type') === 'roku') {
      let rokuReady = false;
      const pendingFrames = [];
      const roku = openRokuEcp2Socket(ip, {
        onAuthenticated() {
          rokuReady = true;
          sendClient({ notify: 'bridge-authenticated', status: '200' });
          while (pendingFrames.length > 0) roku.sendJson(pendingFrames.shift());
        },
        onMessage(rawText) { sendClient(rawText); },
        onClose() { if (!clientSocket.destroyed) clientSocket.end(); }
      });

      const parser = new WsFrameParser((op, payload) => {
        if (op === 0x08) { roku.close(); clientSocket.end(); return; }
        if (op === 0x09) { clientSocket.write(encodeWsFrame(payload, 0x0a, false)); return; }
        if (op !== 0x01) return;
        const text = payload.toString('utf8');
        if (rokuReady) roku.sendJson(text);
        else pendingFrames.push(text);
      });
      if (head && head.length > 0) parser.push(head);
      clientSocket.on('data', c => parser.push(c));
      clientSocket.on('error', () => roku.close());
      clientSocket.on('close', () => roku.close());
      return;
    }

    // Route B: Fire TV & Android TV Unified Low-Latency Session
    const type = u.searchParams.get('type');
    const store = loadAuthStore();

    if (type === 'firetv') {
      if (!store.firetv[ip]?.token) {
        sendClient({ notify: 'pairing-required', type: 'firetv', pinLength: 4 });
      } else {
        wakeFireTvDaemon(ip).then(() => {
          sendClient({ notify: 'device-ready', type: 'firetv', protocol: 'Fire TV', activeApp: 'Ready', powerMode: 'PowerOn' });
          executeFireTvCommand(ip, { action: 'query-apps' }).then(r => {
            if (r.apps && r.apps.length > 0) sendClient({ notify: 'apps-list', apps: r.apps });
          });
        });
      }

      const parser = new WsFrameParser(async (op, payload) => {
        if (op === 0x08) { clientSocket.end(); return; }
        if (op === 0x09) { clientSocket.write(encodeWsFrame(payload, 0x0a, false)); return; }
        if (op !== 0x01) return;
        let cmd;
        try { cmd = JSON.parse(payload.toString('utf8')); } catch { return; }
        const res = await executeFireTvCommand(ip, cmd);
        if (res.needsPairing) {
          sendClient({ notify: 'pairing-required', type: 'firetv', pinLength: 4 });
        } else if (cmd['request-id']) {
          sendClient({ 'response-id': cmd['request-id'], status: String(res.status || 200), apps: res.apps });
        }
      });
      if (head && head.length > 0) parser.push(head);
      clientSocket.on('data', c => parser.push(c));
      return;
    }

    if (type === 'androidtv') {
      let detach = null;
      if (!store.androidtv[ip]?.paired) {
        sendClient({ notify: 'pairing-required', type: 'androidtv', pinLength: 6 });
      } else {
        const sess = getOrCreateAtvControlSession(ip);
        if (sess.ready) {
          sendClient({
            notify: 'device-ready',
            type: 'androidtv',
            protocol: 'Android TV',
            activeApp: sess.activeApp,
            powerMode: sess.powerOn ? 'PowerOn' : 'Standby'
          });
        }
        const listener = ev => {
          if (ev.type === 'ready' || ev.type === 'state') {
            sendClient({
              notify: 'device-ready',
              type: 'androidtv',
              protocol: 'Android TV',
              activeApp: ev.activeApp,
              powerMode: ev.powerOn ? 'PowerOn' : 'Standby'
            });
          } else if (ev.type === 'pairing-required') {
            sendClient({ notify: 'pairing-required', type: 'androidtv', pinLength: 6 });
          }
        };
        sess.listeners.add(listener);
        detach = () => sess.listeners.delete(listener);
      }

      const parser = new WsFrameParser((op, payload) => {
        if (op === 0x08) { detach?.(); clientSocket.end(); return; }
        if (op === 0x09) { clientSocket.write(encodeWsFrame(payload, 0x0a, false)); return; }
        if (op !== 0x01) return;
        let cmd;
        try { cmd = JSON.parse(payload.toString('utf8')); } catch { return; }
        const freshStore = loadAuthStore();
        if (!freshStore.androidtv[ip]?.paired) {
          sendClient({ notify: 'pairing-required', type: 'androidtv', pinLength: 6 });
          return;
        }
        const sess = getOrCreateAtvControlSession(ip);
        if (cmd.action === 'key') {
          const code = ATV_KEYCODES[cmd.key];
          if (code) sess.sendKeyCode(code);
        } else if (cmd.action === 'char') {
          const code = charToAtvKeyCode(cmd.char || '');
          if (code) sess.sendKeyCode(code);
        } else if (cmd.action === 'launch') {
          const link = ATV_APP_LINKS[cmd.appId] || cmd.appId;
          if (link) sess.sendAppLink(link);
        }
        if (cmd['request-id']) {
          sendClient({ 'response-id': cmd['request-id'], status: '200' });
        }
      });
      if (head && head.length > 0) parser.push(head);
      clientSocket.on('data', c => parser.push(c));
      clientSocket.on('close', () => detach?.());
      clientSocket.on('error', () => detach?.());
    }
  });

  return server;
}

if (process.argv[1] && path.resolve(process.argv[1]) === path.resolve(fileURLToPath(import.meta.url))) {
  const srv = createBridgeServer();
  srv.listen(PORT, '0.0.0.0', () => {
    console.log(`Universal Home Remote Bridge (Roku ECP-2 + Fire TV + Android TV) listening on http://0.0.0.0:${PORT}`);
  });
}
