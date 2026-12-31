#!/usr/bin/env node
/**
 * Optional Zero-Dependency Roku ECP-2 LAN Bridge (Node.js >= 20, no npm install needed)
 *
 * Usage:
 *   node bridge.mjs              # listens on 0.0.0.0:8065
 *   PORT=9000 node bridge.mjs
 *
 * When to use:
 * - Your iPhone PWA already tries Direct Browser ECP-2 (`ws://<tv-ip>:8060/ecp-session`) first.
 * - If a Roku OS firmware rejects browser `Origin` headers (requiring `Sec-WebSocket-Origin: Android`
 *   with no browser Origin) OR you open the remote over HTTPS, run this script on any LAN device
 *   and optionally paste `http://<lan-ip>:8065` into "ECP-2 Relay Bridge" in the TVs sheet.
 */

import http from 'node:http';
import net from 'node:net';
import crypto from 'node:crypto';
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const PORT = Number(process.env.PORT || 8065);
const WS_GUID = '258EAFA5-E914-47DA-95CA-C5AB0DC85B11';
const ROKU_RAW_KEY = '95E610D0-7C29-44EF-FB0F-97F1FCE4C297';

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

// Minimal RFC 6455 Frame Encoder / Decoder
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
    for (let i = 0; i < len; i++) {
      frame[offset + i] = data[i] ^ maskBytes[i & 3];
    }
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

function parseHostPort(ipSpec) {
  const idx = ipSpec.lastIndexOf(':');
  if (idx > 0) {
    return { host: ipSpec.slice(0, idx), port: Number(ipSpec.slice(idx + 1)) || 8060 };
  }
  return { host: ipSpec, port: 8060 };
}

// Opens an authenticated ECP-2 WebSocket to a Roku TV with official Android headers (no browser Origin)
export function openRokuEcp2Socket(ipSpec, { onAuthenticated, onMessage, onClose }) {
  const { host, port } = parseHostPort(ipSpec);
  const socket = net.connect({ host, port });
  const wsKey = crypto.randomBytes(16).toString('base64');
  let upgraded = false;
  let authed = false;
  let headerBuf = Buffer.alloc(0);

  const parser = new WsFrameParser((opcode, payload) => {
    if (opcode === 0x08) {
      socket.end();
      return;
    }
    if (opcode === 0x09) {
      socket.write(encodeWsFrame(payload, 0x0a, true));
      return;
    }
    if (opcode !== 0x01) return;
    const text = payload.toString('utf8');
    let msg;
    try { msg = JSON.parse(text); } catch { return; }

    if (!authed && msg.notify === 'authenticate' && msg['param-challenge']) {
      const resp = computeEcp2Response(msg['param-challenge']);
      const authFrame = JSON.stringify({
        request: 'authenticate',
        'request-id': '0',
        'param-response': resp
      });
      socket.write(encodeWsFrame(authFrame, 0x01, true));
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
    const req = [
      'GET /ecp-session HTTP/1.1',
      `Host: ${host}:${port}`,
      'Upgrade: websocket',
      'Connection: Upgrade',
      `Sec-WebSocket-Key: ${wsKey}`,
      'Sec-WebSocket-Version: 13',
      'Sec-WebSocket-Protocol: ecp-2',
      'Sec-WebSocket-Origin: Android',
      '\r\n'
    ].join('\r\n');
    socket.write(req);
  });

  socket.on('data', chunk => {
    if (!upgraded) {
      headerBuf = Buffer.concat([headerBuf, chunk]);
      const sep = headerBuf.indexOf('\r\n\r\n');
      if (sep === -1) return;
      const headStr = headerBuf.subarray(0, sep).toString('utf8');
      if (!headStr.startsWith('HTTP/1.1 101')) {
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
  const cleanup = () => {
    if (closed) return;
    closed = true;
    onClose?.();
  };
  socket.on('error', cleanup);
  socket.on('close', cleanup);

  return {
    sendJson(objOrStr) {
      if (closed || !upgraded) return;
      const str = typeof objOrStr === 'string' ? objOrStr : JSON.stringify(objOrStr);
      socket.write(encodeWsFrame(str, 0x01, true));
    },
    close() {
      try { socket.destroy(); } catch {}
    }
  };
}

const MIME = {
  '.html': 'text/html; charset=utf-8',
  '.js': 'text/javascript; charset=utf-8',
  '.mjs': 'text/javascript; charset=utf-8',
  '.webmanifest': 'application/manifest+json',
  '.svg': 'image/svg+xml',
  '.png': 'image/png'
};

export function createBridgeServer() {
  const server = http.createServer((req, res) => {
    res.setHeader('Access-Control-Allow-Origin', '*');
    res.setHeader('Access-Control-Allow-Methods', 'GET, POST, OPTIONS');
    res.setHeader('Access-Control-Allow-Headers', 'Content-Type');
    if (req.method === 'OPTIONS') {
      res.writeHead(204);
      res.end();
      return;
    }

    const u = new URL(req.url, 'http://localhost');

    if (u.pathname === '/api/devices' || u.pathname === '/api/health') {
      res.writeHead(200, { 'content-type': 'application/json; charset=utf-8' });
      res.end(JSON.stringify({ ok: true, ecp2Bridge: true }));
      return;
    }

    // HTTP-to-ECP-2 one-shot translator fallback (/api/ecp?ip=...&path=/keypress/Home)
    if (u.pathname === '/api/ecp') {
      const ip = u.searchParams.get('ip') || '';
      const ecpPath = u.searchParams.get('path') || '';
      if (!ip || !ecpPath) {
        res.writeHead(400, { 'content-type': 'text/plain' });
        res.end('Missing ip or path');
        return;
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

      if (!payload) {
        res.writeHead(400, { 'content-type': 'text/plain' });
        res.end('Unsupported ECP path');
        return;
      }

      let done = false;
      const timer = setTimeout(() => {
        if (done) return;
        done = true;
        roku.close();
        res.writeHead(504, { 'content-type': 'text/plain' });
        res.end('ECP-2 timeout');
      }, 3500);

      const roku = openRokuEcp2Socket(ip, {
        onAuthenticated() {
          roku.sendJson(payload);
        },
        onMessage(_raw, msg) {
          if (done || String(msg['response-id']) !== '1') return;
          done = true;
          clearTimeout(timer);
          roku.close();
          const code = Number(msg.status) || 200;
          const body = msg['content-data'] ? Buffer.from(msg['content-data'], 'base64') : Buffer.alloc(0);
          res.writeHead(code, { 'content-type': msg['content-type'] || 'text/plain; charset=utf-8' });
          res.end(body);
        },
        onClose() {
          if (done) return;
          done = true;
          clearTimeout(timer);
          res.writeHead(502, { 'content-type': 'text/plain' });
          res.end('Roku connection closed');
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

  // Duplex WebSocket Relay: Browser <-> Bridge <-> Roku TV (/api/ecp-ws?ip=...)
  server.on('upgrade', (req, clientSocket, head) => {
    const u = new URL(req.url, 'http://localhost');
    const ip = u.searchParams.get('ip') || '';
    const key = req.headers['sec-websocket-key'];
    if (u.pathname !== '/api/ecp-ws' || !ip || !key) {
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

    let rokuReady = false;
    const pendingClientFrames = [];

    const roku = openRokuEcp2Socket(ip, {
      onAuthenticated() {
        rokuReady = true;
        clientSocket.write(encodeWsFrame(JSON.stringify({ notify: 'bridge-authenticated', status: '200' }), 0x01, false));
        while (pendingClientFrames.length > 0) {
          roku.sendJson(pendingClientFrames.shift());
        }
      },
      onMessage(rawText) {
        if (!clientSocket.destroyed) {
          clientSocket.write(encodeWsFrame(rawText, 0x01, false));
        }
      },
      onClose() {
        if (!clientSocket.destroyed) clientSocket.end();
      }
    });

    const clientParser = new WsFrameParser((opcode, payload) => {
      if (opcode === 0x08) {
        roku.close();
        clientSocket.end();
        return;
      }
      if (opcode === 0x09) {
        clientSocket.write(encodeWsFrame(payload, 0x0a, false));
        return;
      }
      if (opcode !== 0x01) return;
      const text = payload.toString('utf8');
      if (rokuReady) roku.sendJson(text);
      else pendingClientFrames.push(text);
    });

    if (head && head.length > 0) clientParser.push(head);
    clientSocket.on('data', chunk => clientParser.push(chunk));
    clientSocket.on('error', () => roku.close());
    clientSocket.on('close', () => roku.close());
  });

  return server;
}

// Run standalone if invoked directly (`node bridge.mjs`)
if (process.argv[1] && path.resolve(process.argv[1]) === path.resolve(fileURLToPath(import.meta.url))) {
  const srv = createBridgeServer();
  srv.listen(PORT, '0.0.0.0', () => {
    console.log(`Roku ECP-2 Native Bridge listening on http://0.0.0.0:${PORT}`);
  });
}
