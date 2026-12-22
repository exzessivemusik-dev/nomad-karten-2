// tools/karten/build.ts
import { DatabaseSync } from "node:sqlite";
import { gunzipSync, gzipSync } from "node:zlib";
import { existsSync, mkdirSync, readdirSync, readFileSync, rmSync, statSync, writeFileSync } from "node:fs";
import { execFileSync, fork } from "node:child_process";
import { availableParallelism } from "node:os";
import { tmpdir } from "node:os";
import { join as join2 } from "node:path";

// src/codec.ts
var TOL = { fine: 1.54, mid: 1.75, low: 1.75 };
function read(b) {
  const o = [];
  let p = 0;
  const vi = () => {
    let r = 0, m = 1, c;
    do {
      c = b[p++];
      r += (c & 127) * m;
      m *= 128;
    } while (c > 127);
    return r;
  };
  while (p < b.length) {
    const t = vi(), w = t & 7, f = t >>> 3;
    if (w === 0) o.push([f, 0, vi()]);
    else if (w === 2) {
      const n = vi();
      o.push([f, 2, b.subarray(p, p += n)]);
    } else {
      const n = w === 1 ? 8 : 4;
      o.push([f, w, b.subarray(p, p += n)]);
    }
  }
  return o;
}
var ints = (b) => {
  const o = [];
  let r = 0, m = 1;
  for (let i = 0; i < b.length; i++) {
    const c = b[i];
    r += (c & 127) * m;
    if (c > 127) m *= 128;
    else {
      o.push(r);
      r = 0;
      m = 1;
    }
  }
  return o;
};
var zig = (n) => n % 2 ? -(n + 1) / 2 : n / 2;
var zag = (n) => n < 0 ? -2 * n - 1 : 2 * n;
var Out = class {
  b = new Uint8Array(1024);
  n = 0;
  room(k) {
    if (this.n + k > this.b.length) {
      const x = new Uint8Array(Math.max(this.b.length * 2, this.n + k));
      x.set(this.b);
      this.b = x;
    }
  }
  v(n) {
    this.room(8);
    while (n > 127) {
      this.b[this.n++] = n % 128 | 128;
      n = Math.floor(n / 128);
    }
    this.b[this.n++] = n;
  }
  raw(x) {
    this.room(x.length);
    this.b.set(x, this.n);
    this.n += x.length;
  }
  end() {
    return this.b.subarray(0, this.n);
  }
};
var D = new TextDecoder();
var E = new TextEncoder();
var RINGS = 3;
function parse(buf, Q, tol, raw) {
  const out2 = [];
  for (const [f, , lb] of read(new Uint8Array(buf))) {
    if (f !== 3) continue;
    const L = read(lb), name = D.decode(L.find((x) => x[0] === 1)[2]), ex = L.find((x) => x[0] === 5)?.[2] ?? 4096, keys = L.filter((x) => x[0] === 3).map((x) => D.decode(x[2])), vals = L.filter((x) => x[0] === 4).map((x) => x[2]), k = Q / ex, G = /* @__PURE__ */ new Map();
    for (const [g, , fb] of L) {
      if (g !== 2) continue;
      const P = read(fb), t = ints(P.find((x2) => x2[0] === 2)?.[2] ?? new Uint8Array()), type = P.find((x2) => x2[0] === 3)?.[2] ?? 1, geo = ints(P.find((x2) => x2[0] === 4)[2]), lines = [];
      let p = 0, x = 0, y = 0, cur = [];
      while (p < geo.length) {
        const c = geo[p++], op = c & 7, n = c >> 3;
        if (op === 7) continue;
        for (let i = 0; i < n; i++) {
          x += zig(geo[p++]);
          y += zig(geo[p++]);
          if (op === 1 && type !== 1 || !cur.length) {
            cur = [];
            lines.push(cur);
          }
          const a = Math.round(x * k), b = Math.round(y * k), l = cur.length;
          if (type === 1 || !l || cur[l - 2] !== a || cur[l - 1] !== b) cur.push(a, b);
        }
      }
      const id2 = type + "|" + t.join(), h = G.get(id2) ?? { tags: [], type, lines: [] };
      if (!G.has(id2)) {
        for (let i = 0; i < t.length; i += 2) h.tags.push([keys[t[i]], vals[t[i + 1]]]);
        G.set(id2, h);
      }
      if (type === RINGS) {
        let sg2 = 0, skip = false;
        for (const r of lines) {
          while (r.length > 4 && r[0] === r[r.length - 2] && r[1] === r[r.length - 1]) r.length -= 2;
          const a = Math.sign(area(r)), bad = r.length < 6 || !a;
          if (!sg2 && a) sg2 = a;
          if (r === lines[0] || a === sg2) skip = bad;
          if (!bad && !skip) h.lines.push(r);
        }
      } else if (type === 1) for (const r of lines) {
        const o = [];
        for (let i = 0; i < r.length; i += 2) if (r[i] >= 0 && r[i + 1] >= 0 && r[i] < Q && r[i + 1] < Q) o.push(r[i], r[i + 1]);
        if (o.length) h.lines.push(o);
      }
      else for (const r of lines) if (r.length > 2) h.lines.push(r);
    }
    out2.push({ name, groups: [...G.values()].filter((g) => g.lines.length) });
  }
  if (raw) out2.forEach(raw);
  if (tol) thin(out2, Q, tol, !!raw);
  return out2;
}
var area = (r) => {
  let s = 0;
  for (let i = 0, j = r.length - 2; i < r.length; j = i, i += 2) s += r[j] * r[i + 1] - r[i] * r[j + 1];
  return s;
};
var COARSE = { transportation_name: 4, landcover: 3, landuse: 3, water: 2, waterway: 2, boundary: 2.5 };
var COARSE5 = { transportation_name: 0, landcover: 4.5, landuse: 4.5, water: 2.5, waterway: 2.5, boundary: 3.5 };
function thin(ls, Q, base, flat = false) {
  for (const l of ls) {
    const tol = base * ((flat ? COARSE5 : COARSE)[l.name] ?? 1), road = l.name === "transportation", use = /* @__PURE__ */ new Map(), id2 = (x, y) => (x + Q) * 4 * Q + y + Q;
    if (road) for (const g of l.groups) for (const r of g.lines) for (let i = 0; i < r.length; i += 2) {
      const k = id2(r[i], r[i + 1]);
      use.set(k, (use.get(k) ?? 0) + 1);
    }
    const off = (x, y) => x <= 0 || y <= 0 || x >= Q || y >= Q;
    for (const g of l.groups) if (g.type !== 1) g.lines = g.lines.map((r) => {
      const n = r.length / 2, keep = new Uint8Array(n), poly = g.type === RINGS;
      if (n < (poly ? 5 : 3)) return r;
      keep[0] = keep[n - 1] = 1;
      for (let i = 0; i < n; i++) {
        const o2 = off(r[2 * i], r[2 * i + 1]);
        if (road && use.get(id2(r[2 * i], r[2 * i + 1])) > 1) keep[i] = 1;
        if (i && !(flat && road) && o2 !== off(r[2 * i - 2], r[2 * i - 1])) keep[i] = keep[i - 1] = 1;
        if (poly && o2) keep[i] = 1;
      }
      const st = [];
      let a = 0;
      for (let i = 1; i < n; i++) if (keep[i]) {
        st.push([a, i]);
        a = i;
      }
      while (st.length) {
        const [s, e] = st.pop(), x1 = r[2 * s], y1 = r[2 * s + 1], dx = r[2 * e] - x1, dy = r[2 * e + 1] - y1, L = dx * dx + dy * dy;
        let m = -1, w = tol * tol;
        for (let i = s + 1; i < e; i++) {
          const px = r[2 * i] - x1, py = r[2 * i + 1] - y1, t = L ? Math.max(0, Math.min(1, (px * dx + py * dy) / L)) : 0, d = (px - t * dx) ** 2 + (py - t * dy) ** 2;
          if (d > w) {
            w = d;
            m = i;
          }
        }
        if (m > 0) {
          keep[m] = 1;
          st.push([s, m], [m, e]);
        }
      }
      const o = [];
      for (let i = 0; i < n; i++) if (keep[i]) o.push(r[2 * i], r[2 * i + 1]);
      if (poly && (o.length < 6 || Math.sign(area(o)) !== Math.sign(area(r)))) return r;
      return o;
    });
    for (const g of l.groups) if (g.type === 2 && !g.tags.some((t) => t[0] === "brunnel")) {
      const at = /* @__PURE__ */ new Map();
      for (const r of g.lines) {
        const k = id2(r[0], r[1]);
        at.get(k)?.push(r) ?? at.set(k, [r]);
      }
      const dead = /* @__PURE__ */ new Set();
      for (const r of g.lines) {
        if (dead.has(r)) continue;
        for (let z = 0; z < 200; z++) {
          const c = at.get(id2(r[r.length - 2], r[r.length - 1]))?.find((q) => q !== r && !dead.has(q));
          if (!c) break;
          dead.add(c);
          for (let i = 2; i < c.length; i++) r.push(c[i]);
        }
      }
      g.lines = g.lines.filter((r) => !dead.has(r));
    }
  }
}
var order = (l, x, y, end = false) => {
  for (let i = 0; i < l.length; i++) {
    let b = i, rev = false, w = Infinity;
    for (let j = i; j < l.length && w; j++) {
      const r2 = l[j], n = r2.length, d = Math.abs(r2[0] - x) + Math.abs(r2[1] - y), e = n > 2 ? Math.abs(r2[n - 2] - x) + Math.abs(r2[n - 1] - y) : Infinity;
      if (d < w) {
        w = d;
        b = j;
        rev = false;
      }
      if (e < w) {
        w = e;
        b = j;
        rev = true;
      }
    }
    let r = l[b];
    if (rev) {
      const o = [];
      for (let k = r.length - 2; k >= 0; k -= 2) o.push(r[k], r[k + 1]);
      r = o;
    }
    l[b] = l[i];
    l[i] = r;
    x = end ? r[r.length - 2] : r[0];
    y = end ? r[r.length - 1] : r[1];
  }
};
function decodeAll(buf, want = -1) {
  const res = [];
  const b = new Uint8Array(buf);
  let p = 2;
  const rd = (at2) => {
    let r = 0, m = 1, c;
    do {
      c = b[at2.p++];
      r += (c & 127) * m;
      m *= 128;
    } while (c > 127);
    return r;
  }, h = { p };
  const n = rd(h), ns = rd(h), L = [0, 1, 2, 3, 4].map(() => rd(h));
  p = h.p;
  const strs = [], s = { p };
  while (s.p < p + ns) {
    const k = rd(s);
    strs.push(b.subarray(s.p, s.p += k));
  }
  let at = p + ns;
  const S = L.map((k) => {
    const o = { p: at };
    at += k;
    return o;
  });
  for (let i = 0; i < n; i++) {
    const nl = rd(S[0]);
    if (!nl) continue;
    const hit = want < 0 || i === want, out2 = new Out();
    if (nl === 1) {
      if (hit) res[i] = new ArrayBuffer(0);
      continue;
    }
    const q = rd(S[0]);
    for (let l = 1; l < nl; l++) {
      const name = strs[rd(S[0])], ng = rd(S[0]), feats = new Out(), nk = /* @__PURE__ */ new Map(), nv = /* @__PURE__ */ new Map();
      let px = 0, py = 0;
      for (let g = 0; g < ng; g++) {
        const c = rd(S[0]), type = c & 3, tg = new Out();
        for (let j = 0; j < c >> 2; j++) {
          const k = rd(S[0]), v = rd(S[0]);
          if (!nk.has(k)) nk.set(k, nk.size);
          if (!nv.has(v)) nv.set(v, nv.size);
          tg.v(nk.get(k));
          tg.v(nv.get(v));
        }
        const m = rd(S[0]), geo = new Out();
        let cx = 0, cy = 0;
        for (let j = 0; j < m; j++) {
          const k = rd(S[1]);
          let x = px += zig(rd(S[2])), y2 = py += zig(rd(S[2]));
          if (!hit) {
            for (let e = 1; e < k; e++) {
              rd(S[3]);
              rd(S[4]);
            }
            continue;
          }
          geo.v(type === 1 ? k * 8 + 1 : 9);
          geo.v(zag(x - cx));
          geo.v(zag(y2 - cy));
          if (type !== 1 && k > 1) geo.v((k - 1) * 8 + 2);
          for (let e = 1; e < k; e++) {
            const dx = rd(S[3]), dy = rd(S[4]);
            geo.v(dx);
            geo.v(dy);
            x += zig(dx);
            y2 += zig(dy);
          }
          if (type === RINGS) geo.v(15);
          cx = x;
          cy = y2;
        }
        if (!hit) continue;
        const f = new Out();
        if (tg.n) {
          f.v(18);
          f.v(tg.n);
          f.raw(tg.end());
        }
        f.v(24);
        f.v(type);
        f.v(34);
        f.v(geo.n);
        f.raw(geo.end());
        feats.v(18);
        feats.v(f.n);
        feats.raw(f.end());
      }
      if (!hit) continue;
      const y = new Out();
      y.v(120);
      y.v(2);
      y.v(10);
      y.v(name.length);
      y.raw(name);
      y.raw(feats.end());
      for (const k of nk.keys()) {
        y.v(26);
        y.v(strs[k].length);
        y.raw(strs[k]);
      }
      for (const v of nv.keys()) {
        y.v(34);
        y.v(strs[v].length);
        y.raw(strs[v]);
      }
      y.v(40);
      y.v(q);
      out2.v(26);
      out2.v(y.n);
      out2.raw(y.end());
    }
    if (hit) {
      res[i] = out2.end().slice().buffer;
      if (want >= 0) break;
    }
  }
  return res;
}
var writeTiles = (ts) => ts.map((t) => {
  if (!t) return void 0;
  const out2 = new Out();
  for (const l of t.ls) {
    const feats = new Out(), nk = /* @__PURE__ */ new Map(), nv = /* @__PURE__ */ new Map();
    for (const g of l.groups) {
      const tg = new Out();
      for (const [k, v] of g.tags) {
        if (!nk.has(k)) nk.set(k, nk.size);
        if (!nv.has(v)) nv.set(v, nv.size);
        tg.v(nk.get(k));
        tg.v(nv.get(v));
      }
      const geo = new Out();
      let cx = 0, cy = 0;
      for (const r of g.lines) {
        const k = r.length / 2;
        geo.v(g.type === 1 ? k * 8 + 1 : 9);
        geo.v(zag(r[0] - cx));
        geo.v(zag(r[1] - cy));
        if (g.type !== 1 && k > 1) geo.v((k - 1) * 8 + 2);
        for (let e = 2; e < r.length; e += 2) {
          geo.v(zag(r[e] - r[e - 2]));
          geo.v(zag(r[e + 1] - r[e - 1]));
        }
        if (g.type === RINGS) geo.v(15);
        cx = r[r.length - 2];
        cy = r[r.length - 1];
      }
      const f = new Out();
      if (tg.n) {
        f.v(18);
        f.v(tg.n);
        f.raw(tg.end());
      }
      f.v(24);
      f.v(g.type);
      f.v(34);
      f.v(geo.n);
      f.raw(geo.end());
      feats.v(18);
      feats.v(f.n);
      feats.raw(f.end());
    }
    const y = new Out(), nm = E.encode(l.name);
    y.v(120);
    y.v(2);
    y.v(10);
    y.v(nm.length);
    y.raw(nm);
    y.raw(feats.end());
    for (const k of nk.keys()) {
      const b = E.encode(k);
      y.v(26);
      y.v(b.length);
      y.raw(b);
    }
    for (const v of nv.keys()) {
      y.v(34);
      y.v(v.length);
      y.raw(v);
    }
    y.v(40);
    y.v(t.q);
    out2.v(26);
    out2.v(y.n);
    out2.raw(y.end());
  }
  return out2.end().slice().buffer;
});

// src/rc.ts
var TOP = 2 ** 24;
var SQ = [1, 2, 3, 6, 10, 16, 27, 45, 73, 120, 194, 310, 488, 747, 1101, 1546, 2047, 2549, 2994, 3348, 3607, 3785, 3901, 3975, 4022, 4050, 4068, 4079, 4085, 4089, 4092, 4093, 4094];
var SQT = new Int16Array(4096);
var ST = new Int16Array(4096);
for (let d = -2048; d < 2048; d++) {
  const w = d & 127, i = (d >> 7) + 16;
  SQT[d + 2048] = d < -2047 ? 1 : SQ[i] * (128 - w) + SQ[Math.min(32, i + 1)] * w + 64 >> 7;
}
{
  let p = 0;
  for (let x = -2047; x <= 2047; x++) {
    const v = SQT[x + 2048];
    for (let i = p; i <= v; i++) ST[i] = x;
    p = Math.max(p, v + 1);
  }
  for (let i = p; i < 4096; i++) ST[i] = 2047;
}
var pool = null;
var Coder = class {
  /** src vorhanden: lesen, sonst schreiben. Der Speicher wird geteilt: immer nur ein Ablauf zur selben Zeit */
  constructor(size, src2 = null, blank = true) {
    this.src = src2;
    const p = pool?.[0].length === size ? pool : pool = [new Uint16Array(size), new Uint16Array(size)];
    this.a = p[0];
    this.b = p[1];
    if (blank) {
      this.a.fill(32768);
      this.b.fill(32768);
    }
    if (src2) for (let i = 0; i < 4; i++) this.code = this.code * 256 + this.next() >>> 0;
  }
  src;
  a;
  b;
  w = new Int32Array(1024).fill(40960);
  range = 4294967295;
  low = 0;
  cache = 0;
  pend = 1;
  code = 0;
  p = 0;
  out = new Uint8Array(4096);
  n = 0;
  /** Üben: Wahrscheinlichkeiten lernen, ohne etwas zu schreiben oder zu lesen */
  dry = false;
  next() {
    return this.src[this.p++] ?? 0;
  }
  /** Gelernter Zustand, damit das Üben nur einmal je Sitzung nötig ist */
  save() {
    return [this.a.slice(), this.b.slice(), this.w.slice()];
  }
  load(s) {
    this.a.set(s[0]);
    this.b.set(s[1]);
    this.w.set(s[2]);
  }
  /** Ein Bit mit Wahrscheinlichkeit p (von 4096) für 1 */
  raw(p, v) {
    if (this.dry) return v;
    const bound = (this.range >>> 12) * p;
    if (this.src) {
      if (this.code < bound) {
        v = 1;
        this.range = bound;
      } else {
        v = 0;
        this.code = this.code - bound >>> 0;
        this.range = this.range - bound >>> 0;
      }
      while (this.range < TOP) {
        this.code = (this.code << 8 | this.next()) >>> 0;
        this.range = this.range << 8 >>> 0;
      }
    } else {
      if (v) this.range = bound;
      else {
        this.low += bound;
        this.range = this.range - bound >>> 0;
      }
      while (this.range < TOP) {
        this.range = this.range << 8 >>> 0;
        this.shift();
      }
    }
    return v;
  }
  bit(c, v = 0) {
    const a = this.a, b = this.b, x = a[c], y = b[c], p = x + y >>> 5;
    v = this.raw(p < 48 ? 48 : p > 4048 ? 4048 : p, v);
    if (v) {
      a[c] = x + (65535 - x >> 4);
      b[c] = y + (65535 - y >> 7);
    } else {
      a[c] = x - (x >> 4);
      b[c] = y - (y >> 7);
    }
    return v;
  }
  learn(c, v) {
    const a = this.a, b = this.b, x = a[c], y = b[c];
    if (v) {
      a[c] = x + (65535 - x >> 4);
      b[c] = y + (65535 - y >> 6);
    } else {
      a[c] = x - (x >> 4);
      b[c] = y - (y >> 6);
    }
  }
  /** Mischt zwei Vorhersagen, s wählt den Satz Gewichte */
  mix2(c, d, s, v = 0) {
    const w = this.w, i = s * 2, x = ST[this.a[c] + this.b[c] >>> 5], y = ST[this.a[d] + this.b[d] >>> 5];
    let z = w[i] * x + w[i + 1] * y >> 16;
    z = z > 2047 ? 2047 : z < -2047 ? -2047 : z;
    const p = SQT[z + 2048];
    v = this.raw(p < 24 ? 24 : p > 4072 ? 4072 : p, v);
    const e = ((v << 12) - p) * 6;
    w[i] += x * e + 512 >> 10;
    w[i + 1] += y * e + 512 >> 10;
    this.learn(c, v);
    this.learn(d, v);
    return v;
  }
  /** Mischt drei Vorhersagen, für Texte */
  mix3(c, d, f, s, v = 0) {
    const w = this.w, i = 900 + s * 3, x = ST[this.a[c] + this.b[c] >>> 5], y = ST[this.a[d] + this.b[d] >>> 5], u = ST[this.a[f] + this.b[f] >>> 5];
    let z = w[i] * x + w[i + 1] * y + w[i + 2] * u >> 16;
    z = z > 2047 ? 2047 : z < -2047 ? -2047 : z;
    const p = SQT[z + 2048];
    v = this.raw(p < 24 ? 24 : p > 4072 ? 4072 : p, v);
    const e = ((v << 12) - p) * 6;
    w[i] += x * e + 512 >> 10;
    w[i + 1] += y * e + 512 >> 10;
    w[i + 2] += u * e + 512 >> 10;
    this.learn(c, v);
    this.learn(d, v);
    this.learn(f, v);
    return v;
  }
  put(x) {
    if (this.n === this.out.length) {
      const o = new Uint8Array(this.n * 2);
      o.set(this.out);
      this.out = o;
    }
    this.out[this.n++] = x;
  }
  shift() {
    if (this.low < 4278190080 || this.low >= 2 ** 32) {
      const c = this.low >= 2 ** 32 ? 1 : 0;
      let x = this.cache;
      do {
        this.put(x + c & 255);
        x = 255;
      } while (--this.pend);
      this.cache = Math.floor(this.low / TOP) & 255;
    }
    this.pend++;
    this.low = this.low % TOP * 256;
  }
  end() {
    for (let i = 0; i < 5; i++) this.shift();
    return this.out.slice(1, this.n);
  }
  /** Bitbaum mit w Ebenen, belegt 2^w Plätze ab c */
  tree(c, w, v = 0) {
    let m = 1;
    for (let i = w - 1; i >= 0; i--) m = m * 2 + this.bit(c + m, v >> i & 1);
    return m - (1 << w);
  }
  /** Zahl ab 0: erst Länge, dann führende Bits mit Gedächtnis. Belegt NUM Plätze ab c */
  num(c, v = 0) {
    const w = this.tree(c, 5, v ? 32 - Math.clz32(v) : 0);
    if (w < 2) return w;
    let m = 1;
    const top = Math.min(3, w - 1), base = c + 32 + Math.min(w, 12) * 8;
    for (let i = 0; i < top; i++) m = m * 2 + this.bit(base + (m & 7), v >> w - 2 - i & 1);
    for (let i = w - 2 - top; i >= 0; i--) m = m * 2 + this.bit(c + 136 + Math.min(i, 15), v >> i & 1);
    return m;
  }
  /** Wie num, aus zwei Blickwinkeln vorhergesagt. Länge einstellig hochgezählt, das braucht weniger Schritte */
  num2(a, b, v = 0) {
    const w0 = v ? 32 - Math.clz32(v) : 0;
    let m = 1;
    for (let i = 3; i >= 0; i--) m = m * 2 + this.mix2(a + m, b + m, 16 + m, w0 >> i & 1);
    const w = m - 16;
    if (w < 2) return w;
    m = 1;
    const top = Math.min(3, w - 1), o = 32 + Math.min(w, 12) * 8;
    for (let i = 0; i < top; i++) m = m * 2 + this.mix2(a + o + (m & 7), b + o + (m & 7), 64 + (m & 7), v >> w - 2 - i & 1);
    for (let i = w - 2 - top; i >= 0; i--) m = m * 2 + this.bit(a + 136 + Math.min(i, 15), v >> i & 1);
    return m;
  }
};
var NUM = 152;

// src/codec5.ts
var D2 = new TextDecoder();
var E2 = new TextEncoder();
var RINGS2 = 3;
var CL = { transportation: 0, transportation_name: 1, water: 2, waterway: 3, landcover: 4, landuse: 5, boundary: 6 };
var bl = (n) => n ? 32 - Math.clz32(Math.abs(n)) : 0;
var sg = (n) => n > 0 ? 2 : n < 0 ? 1 : 0;
var id = (x, y) => (x + 8192) * 65536 + y + 8192;
function clip(r, Q) {
  const out2 = [];
  let cur = [];
  const flush = () => {
    if (cur.length > 2) out2.push(cur);
    cur = [];
  };
  for (let i = 2; i < r.length; i += 2) {
    const ax = r[i - 2], ay = r[i - 1], bx = r[i], by = r[i + 1], dx = bx - ax, dy = by - ay;
    let t0 = 0, t1 = 1, ok = true;
    for (const [q, w] of [[-dx, ax], [dx, Q - ax], [-dy, ay], [dy, Q - ay]]) if (!q) {
      if (w < 0) ok = false;
    } else {
      const t = w / q;
      if (q < 0) t0 = Math.max(t0, t);
      else t1 = Math.min(t1, t);
    }
    if (!ok || t0 >= t1) {
      flush();
      continue;
    }
    const at = (t, e) => t === e ? e ? [bx, by] : [ax, ay] : [Math.round(ax + t * dx), Math.round(ay + t * dy)], [px, py] = at(t0, 0), [sx, sy] = at(t1, 1);
    if (!cur.length || cur[cur.length - 2] !== px || cur[cur.length - 1] !== py) {
      flush();
      cur = [px, py];
    }
    if (sx !== px || sy !== py) cur.push(sx, sy);
    if (t1 < 1) flush();
  }
  flush();
  return out2;
}
var area2 = (r) => {
  let s = 0;
  for (let i = 0, j = r.length - 2; i < r.length; j = i, i += 2) s += r[j] * r[i + 1] - r[i] * r[j + 1];
  return Math.abs(s) / 2;
};
var TINY = { landcover: 160, landuse: 160, water: 14 };
function prepare(t, i, block) {
  if (!t.b?.byteLength) return { q: t.q, ls: [] };
  const names = {}, ls = parse(t.b, t.q, t.tol, (l) => {
    if (block && i) {
      for (const g of l.groups) if (g.type === 2) g.lines = g.lines.flatMap((r) => clip(r, t.q));
    }
    if (l.name === "transportation_name") l.groups.forEach((g, n) => {
      names[n] = g.lines.map((r) => [...r]);
    });
  }).map((l) => {
    if (l.name === "transportation") l.groups = l.groups.filter((g) => g.type === 2);
    return l;
  }).filter((l) => !(block && !i && /^(transportation|water|waterway)$/.test(l.name)));
  for (const l of ls) for (const g of l.groups) if (g.type === RINGS2 && TINY[l.name]) {
    const big = [];
    let skip = false, first = true;
    for (const r of g.lines) {
      const outer = first || sign(r) === sign(g.lines[0]);
      first = false;
      if (outer) skip = area2(r) < TINY[l.name];
      if (!skip && (outer || area2(r) >= TINY[l.name])) big.push(r);
    }
    g.lines = big;
  }
  const road = ls.find((l) => l.name === "transportation"), nm = ls.find((l) => l.name === "transportation_name");
  if (road && nm) {
    const V = /* @__PURE__ */ new Set();
    for (const g of road.groups) if (g.type === 2) for (const r of g.lines) for (let j = 0; j < r.length; j += 2) V.add(id(r[j], r[j + 1]));
    nm.groups.forEach((g, n) => {
      const src2 = names[n];
      if (!src2) return;
      const o = [];
      for (const r of src2) {
        const k = [];
        for (let j = 0; j < r.length; j += 2) if (V.has(id(r[j], r[j + 1])) && !(k[k.length - 2] === r[j] && k[k.length - 1] === r[j + 1])) k.push(r[j], r[j + 1]);
        if (k.length > 2) o.push(k);
      }
      if (o.length) g.lines = chain(o);
    });
  }
  for (const l of ls) l.groups = l.groups.filter((g) => g.lines.length);
  return { q: t.q, ls: ls.filter((l) => l.groups.length) };
}
var sign = (r) => {
  let s = 0;
  for (let i = 0, j = r.length - 2; i < r.length; j = i, i += 2) s += r[j] * r[i + 1] - r[i] * r[j + 1];
  return Math.sign(s);
};
var chain = (ls) => {
  const at = /* @__PURE__ */ new Map();
  for (const r of ls) {
    const k = id(r[0], r[1]);
    at.get(k)?.push(r) ?? at.set(k, [r]);
  }
  const dead = /* @__PURE__ */ new Set();
  for (const r of ls) {
    if (dead.has(r)) continue;
    for (let z = 0; z < 200; z++) {
      const c = at.get(id(r[r.length - 2], r[r.length - 1]))?.find((q) => q !== r && !dead.has(q));
      if (!c) break;
      dead.add(c);
      for (let i = 2; i < c.length; i++) r.push(c[i]);
    }
  }
  return ls.filter((r) => !dead.has(r));
};
var PRIME = "Hauptstra\xDFe|Bahnhofstra\xDFe|Am |Auf der |An der |In der |Im |Zum |Zur |Alte |Stra\xDFe|weg|platz|allee|ring|gasse|Rue de la |Rue du |Chemin de |Route de |Avenue |Via |Via della |Strada |Calle |Carretera |Camino |Rua |ulica |Street|Road|Lane|Close|Drive|v\xE4gen|gatan|veien|straat|laan|vej|utca|Dorfstra\xDFe|Schulstra\xDFe|Gartenstra\xDFe|Kirchweg|bach|berg|Waldweg";
var LY = 8;
var S1 = 0;
var S2 = S1 + 65536;
var S3 = S2 + 2 ** 17;
var C0 = S3 + 2 ** 17;
var PX = C0 + NUM * 560;
var PY = PX + LY * 81 * NUM;
var SG = PY + LY * 12 * 9 * NUM;
var QX = SG + 4096;
var QY = QX + LY * 17 * 4 * NUM;
var SIZE = QY + LY * 17 * 24 * NUM;
var sec = (x, y) => {
  const a = Math.abs(x), b = Math.abs(y);
  if (!a && !b) return 16;
  const s = a > b ? b * 5 < a ? 0 : b * 3 < a * 2 ? 1 : 2 : a * 5 < b ? 4 : 3;
  const q = x >= 0 ? y >= 0 ? s : 16 - s : y >= 0 ? 8 - s : 8 + s;
  return q & 15;
};
var warm = null;
var Flow = class {
  constructor(src2, enc) {
    this.enc = enc;
    this.c = new Coder(SIZE, src2, !warm);
  }
  enc;
  c;
  dict = [];
  idx = /* @__PURE__ */ new Map();
  h = [0, 0, 0];
  byte(v) {
    const c = this.c, [a, b, d] = this.h, k2 = S2 + ((a * 2533 + b * 15739 + 77 & 511) << 8), k3 = S3 + ((a * 7989 + b * 1715 + d * 11421 + 13 & 511) << 8);
    let m = 1;
    for (let i = 7; i >= 0; i--) m = m * 2 + c.mix3(S1 + (a << 8) + m, k2 + m, k3 + m, i, v >> i & 1);
    this.h = [m & 255, a, b];
    return m & 255;
  }
  str(b) {
    const n = this.c.num(C0, b?.length ?? 0), o = b ?? new Uint8Array(n);
    this.h = [0, 0, 0];
    for (let i = 0; i < n; i++) o[i] = this.byte(o[i]);
    return o;
  }
  num(k, v = 0) {
    return this.c.num(C0 + NUM * k, v);
  }
  word(k, b) {
    let i = 0;
    if (b) {
      const p = this.idx.get(String.fromCharCode(...b));
      i = p === void 0 ? 0 : this.dict.length - p;
    }
    i = this.num(k, i);
    if (i) return this.dict[this.dict.length - i];
    const w = this.str(b);
    this.idx.set(String.fromCharCode(...w), this.dict.length);
    this.dict.push(w);
    return w;
  }
  run(tiles) {
    const { c, enc } = this, n = this.num(1, tiles.length);
    for (let t = 0; t < n; t++) {
      const T = tiles[t];
      if (!this.num(2, T ? 1 : 0)) {
        tiles[t] = void 0;
        continue;
      }
      const q = this.num(3, T?.q), nl = this.num(4, T?.ls.length), ls = enc ? T.ls : [];
      if (!enc) tiles[t] = { q, ls };
      const VX = [], VY = [], at = /* @__PURE__ */ new Map(), next = /* @__PURE__ */ new Map(), see = (x, y) => {
        at.set(id(x, y), VX.length);
        VX.push(x);
        VY.push(y);
      }, join3 = (a, b) => {
        const l = next.get(a);
        if (!l) next.set(a, [b]);
        else if (!l.includes(b)) l.push(b);
      };
      for (let l = 0; l < nl; l++) {
        const L = enc ? ls[l] : { name: "", groups: [] }, nm = D2.decode(this.word(5, enc ? E2.encode(L.name) : void 0));
        if (!enc) {
          L.name = nm;
          ls.push(L);
        }
        const k = CL[nm] ?? 7, ng = this.num(10 + k, L.groups.length);
        let px = 0, py = 0;
        for (let g = 0; g < ng; g++) {
          const G = enc ? L.groups[g] : { tags: [], type: 0, lines: [] };
          if (!enc) L.groups.push(G);
          G.type = c.tree(C0 + NUM * (20 + k), 2, G.type);
          const nt = this.num(30 + k, G.tags.length);
          for (let i = 0; i < nt; i++) {
            const a = this.word(40 + Math.min(i, 7) + 8 * k, enc ? E2.encode(G.tags[i][0]) : void 0), v = this.word(110 + Math.min(i, 7) + 8 * k, enc ? G.tags[i][1] : void 0);
            if (!enc) G.tags.push([D2.decode(a), v]);
          }
          if (enc && G.type !== RINGS2) order(G.lines, px, py, true);
          const nn = this.num(180 + k * 4 + G.type, G.lines.length), roads = k < 2 && G.type === 2, y0 = k * 4 + G.type;
          for (let j = 0; j < nn; j++) {
            const r = enc ? G.lines[j] : [];
            if (!enc) G.lines.push(r);
            const np = this.num(220 + y0, r.length / 2);
            let x = px, y = py, ox = 0, oy = 0;
            let ref = 0;
            if (roads) {
              if (enc) {
                const p = at.get(id(r[0], r[1]));
                if (p !== void 0) {
                  const back = VX.length - p, far = bl(r[0] - x) + bl(r[1] - y);
                  if (bl(back) < far + (far > 6 ? 2 : 0)) ref = back;
                }
              }
              if (c.bit(C0 + NUM * 300 + k, ref ? 1 : 0)) {
                ref = this.num(302 + k, ref);
                x = VX[VX.length - ref];
                y = VY[VX.length - ref];
              }
            }
            if (!ref) {
              const dx = enc ? r[0] - x : 0, dy = enc ? r[1] - y : 0;
              let ax = this.num(260 + y0, Math.abs(dx));
              if (ax && c.bit(C0 + NUM * 304 + k * 2, dx < 0 ? 1 : 0)) ax = -ax;
              let ay = this.num(320 + Math.min(bl(ax), 9) + 10 * k, Math.abs(dy));
              if (ay && c.bit(C0 + NUM * 304 + 20 + k * 2, dy < 0 ? 1 : 0)) ay = -ay;
              x += ax;
              y += ay;
            }
            if (!enc) r.push(x, y);
            let here = roads ? k ? id(x, y) : (see(x, y), id(x, y)) : 0, from = -1;
            for (let i = 1; i < np; i++) {
              let nx = enc ? r[2 * i] : 0, ny = enc ? r[2 * i + 1] : 0, done = false;
              if (k === 1 && roads) {
                const l2 = (next.get(here) ?? []).filter((z) => z !== from), dir = (z) => {
                  const zx = Math.floor(z / 65536) - 8192 - x, zy = z % 65536 - 8192 - y;
                  return i > 1 ? zx * ox + zy * oy : 0;
                }, sq = (z) => {
                  const zx = Math.floor(z / 65536) - 8192 - x, zy = z % 65536 - 8192 - y;
                  return zx * zx + zy * zy;
                };
                if (l2.length) {
                  if (l2.length > 1 && i > 1) l2.sort((a, b) => {
                    const A = dir(a), B = dir(b), p = Math.sign(A) * A * A * sq(b), w2 = Math.sign(B) * B * B * sq(a);
                    return w2 - p || a - b;
                  });
                  const m = Math.min(l2.length, 7);
                  let w = enc ? l2.indexOf(id(nx, ny)) : 0;
                  if (w < 0 || w >= m) w = m;
                  let z = 0;
                  while (z < m && !c.bit(C0 + NUM * 306 + m * 8 + z + (i > 1 ? 64 : 0), w === z ? 1 : 0)) z++;
                  if (z < m) {
                    done = true;
                    nx = Math.floor(l2[z] / 65536) - 8192;
                    ny = l2[z] % 65536 - 8192;
                  }
                }
              }
              if (!done) {
                const dx = nx - x, dy = ny - y, bx = Math.min(8, bl(ox)), by = Math.min(8, bl(oy)), s = k * 9 + sg(ox) * 3 + sg(oy), d = i > 1 ? sec(ox, oy) : 16, z = k * 17 + d, len = Math.min(3, Math.max(0, bl(Math.abs(ox) + Math.abs(oy)) - 3));
                let ax = c.num2(PX + (k * 81 + (i > 1 ? bx * 9 + by : 0)) * NUM, QX + (z * 4 + len) * NUM, Math.abs(dx));
                if (ax && c.mix2(SG + s * 2, SG + 512 + z * 2, 200, dx < 0 ? 1 : 0)) ax = -ax;
                const e = Math.min(11, bl(ax)) * 2 + (ax < 0 ? 1 : 0);
                let ay = c.num2(PY + ((k * 12 + (e >> 1)) * 9 + (i > 1 ? by : 0)) * NUM, QY + (z * 24 + e) * NUM, Math.abs(dy));
                if (ay && c.mix2(SG + 160 + s * 3 + sg(ax), SG + 1024 + z * 3 + sg(ax), 201, dy < 0 ? 1 : 0)) ay = -ay;
                nx = x + ax;
                ny = y + ay;
              }
              if (!enc) r.push(nx, ny);
              ox = nx - x;
              oy = ny - y;
              x = nx;
              y = ny;
              if (roads) {
                const z = id(x, y);
                if (!k) {
                  see(x, y);
                  join3(here, z);
                  join3(z, here);
                }
                from = here;
                here = z;
              }
            }
            px = x;
            py = y;
          }
        }
      }
    }
  }
};
var KEYS = "class|subclass|brunnel|layer|access|foot|bicycle|surface|name|admin_level|ele|transportation|transportation_name|water|waterway|landcover|landuse|place|boundary|mountain_peak|water_name";
var VALS = "path|track|minor|service|primary|secondary|tertiary|trunk|motorway|rail|footway|steps|cycleway|pedestrian|bridleway|corridor|living_street|bridge|tunnel|ford|paved|unpaved|no|yes|private|designated|permissive|destination|wood|forest|wetland|residential|commercial|industrial|retail|city|town|village|hamlet|suburb|quarter|neighbourhood";
var begin = (src2, enc) => {
  const f = new Flow(src2, enc);
  if (warm) {
    f.c.load(warm.s);
    f.dict = [...warm.d];
    f.idx = new Map(warm.i);
    return f;
  }
  const val = (w) => {
    const b = E2.encode(w), o = new Uint8Array(b.length + 2);
    o[0] = 10;
    o[1] = b.length;
    o.set(b, 2);
    return o;
  }, add = (w) => {
    const k = String.fromCharCode(...w);
    if (!f.idx.has(k)) {
      f.idx.set(k, f.dict.length);
      f.dict.push(w);
    }
  };
  KEYS.split("|").forEach((w) => add(E2.encode(w)));
  VALS.split("|").forEach((w) => add(val(w)));
  f.c.dry = true;
  for (let n = 0; n < 2; n++) for (const w of PRIME.split("|")) f.str(val(w));
  f.c.dry = false;
  warm = { s: f.c.save(), d: [...f.dict], i: new Map(f.idx) };
  return f;
};
function encode5(ts) {
  const block = ts.length === 17, f = begin(null, true);
  f.run(ts.map((t, i) => t.b ? prepare(t, i, block) : void 0));
  const b = f.c.end(), o = new Uint8Array(b.length + 2);
  o[0] = 78;
  o[1] = 5;
  o.set(b, 2);
  return o;
}
var is5 = (b) => b[0] === 78 && b[1] === 5;
function middle(t) {
  const by = /* @__PURE__ */ new Map();
  for (let i = 1; i < 17; i++) {
    const T = t[i];
    if (!T) continue;
    const ox = i - 1 >> 2, oy = i - 1 & 3, k = 1 / 4, w = T.q / 4;
    for (const l of T.ls) {
      if (!/^(transportation|water|waterway)$/.test(l.name)) continue;
      let G = by.get(l.name);
      if (!G) by.set(l.name, G = /* @__PURE__ */ new Map());
      for (const g of l.groups) {
        if (l.name === "transportation" && g.tags.some((x) => x[0] === "subclass" && /^(footway|steps|corridor|platform)$/.test(D2.decode(x[1].subarray(2))))) continue;
        const id2 = g.type + g.tags.map((x) => x[0] + "=" + D2.decode(x[1])).join(), h = G.get(id2) ?? { tags: g.tags, type: g.type, lines: [] };
        G.set(id2, h);
        for (const r of g.lines) {
          const o = [];
          for (let j = 0; j < r.length; j += 2) {
            const x = Math.round(r[j] * k + ox * w), y = Math.round(r[j + 1] * k + oy * w), n = o.length;
            if (!n || o[n - 2] !== x || o[n - 1] !== y) o.push(x, y);
          }
          if (g.type === RINGS2 ? o.length > 5 && area2(o) > 0 : o.length > 2) h.lines.push(o);
        }
      }
    }
  }
  const q = t.find((x) => x)?.q ?? 1024, ls = [...by].map(([name, G]) => ({ name, groups: [...G.values()].filter((g) => g.lines.length) }));
  thin(ls, q, 1.2, true);
  return ls.filter((l) => l.groups.length);
}
function decode5(b) {
  const f = begin(b.subarray(2), false), t = [];
  f.run(t);
  if (t.length !== 17) return writeTiles(t);
  const out2 = writeTiles(t);
  let mid;
  Object.defineProperty(out2, 0, { enumerable: true, configurable: true, get: () => mid ??= writeTiles([{ q: t[0]?.q ?? 1024, ls: [...t[0]?.ls ?? [], ...middle(t)] }])[0] });
  return out2;
}
var openMap = (b) => is5(new Uint8Array(b, 0, 2)) ? decode5(new Uint8Array(b)) : decodeAll(b);

// src/grid.ts
var X = (lon, z) => Math.max(0, Math.min(2 ** z - 1, Math.floor((lon + 180) / 360 * 2 ** z)));
var Y = (lat, z) => {
  const s = Math.sin(lat * Math.PI / 180);
  return Math.max(0, Math.min(2 ** z - 1, Math.floor((0.5 - Math.log((1 + s) / (1 - s)) / (4 * Math.PI)) * 2 ** z)));
};
var latOf = (y, z) => Math.atan(Math.sinh(Math.PI * (1 - 2 * y / 2 ** z))) * 180 / Math.PI;
var lonOf = (x, z) => x / 2 ** z * 360 - 180;
function toLand(ring, lat, lon) {
  let inside = false, best2 = Infinity;
  const kx = 111.2 * Math.cos(lat * Math.PI / 180), ky = 111.2;
  for (let i = 0, j = ring.length - 1; i < ring.length; j = i++) {
    const [x1, y1] = ring[j], [x2, y2] = ring[i];
    if (y1 > lat !== y2 > lat && lon < (x2 - x1) * (lat - y1) / (y2 - y1) + x1) inside = !inside;
    const ax = (x1 - lon) * kx, ay = (y1 - lat) * ky, dx = (x2 - x1) * kx, dy = (y2 - y1) * ky, t = Math.max(0, Math.min(1, -(ax * dx + ay * dy) / (dx * dx + dy * dy || 1)));
    best2 = Math.min(best2, Math.hypot(ax + t * dx, ay + t * dy));
  }
  return inside ? 0 : best2;
}
function landCells(ring) {
  const out2 = [], la = ring.map((p) => p[1]), lo = ring.map((p) => p[0]), y0 = Y(Math.max(...la), 12) - 1, y1 = Y(Math.min(...la), 12) + 1, x0 = X(Math.min(...lo), 12) - 1, x1 = X(Math.max(...lo), 12) + 1, W = x1 - x0 + 1, hit = new Uint8Array(W * (y1 - y0 + 1)), lat = (y) => latOf(y + 0.5, 12), lon = (x) => lonOf(x + 0.5, 12);
  for (let y = y0; y <= y1; y++) {
    const b = lat(y), c = [];
    for (let i = 0, j = ring.length - 1; i < ring.length; j = i++) {
      const [ax, ay] = ring[j], [bx, by] = ring[i];
      if (ay > b !== by > b) c.push((bx - ax) * (b - ay) / (by - ay) + ax);
    }
    c.sort((a, b2) => a - b2);
    for (let x = x0, n = 0; x <= x1; x++) {
      const l = lon(x);
      while (n < c.length && c[n] <= l) n++;
      if (n & 1) hit[(y - y0) * W + x - x0] = 1;
    }
  }
  for (let i = 0, j = ring.length - 1; i < ring.length; j = i++) {
    const [ax, ay] = ring[j], [bx, by] = ring[i], n = Math.max(ay, by) + 0.045, s = Math.min(ay, by) - 0.045, d = 0.045 / Math.cos(n * Math.PI / 180);
    for (let y = Math.max(y0, Y(n, 12)); y <= Math.min(y1, Y(s, 12)); y++) for (let x = Math.max(x0, X(Math.min(ax, bx) - d, 12)); x <= Math.min(x1, X(Math.max(ax, bx) + d, 12)); x++) {
      const q = (y - y0) * W + x - x0;
      if (hit[q]) continue;
      const la2 = lat(y), l = lon(x), kx = 111.2 * Math.cos(la2 * Math.PI / 180), px = (ax - l) * kx, py = (ay - la2) * 111.2, dx = (bx - ax) * kx, dy = (by - ay) * 111.2, t = Math.max(0, Math.min(1, -(px * dx + py * dy) / (dx * dx + dy * dy || 1)));
      if (Math.hypot(px + t * dx, py + t * dy) < 4.5) hit[q] = 1;
    }
  }
  for (let x = x0; x <= x1; x++) for (let y = y0; y <= y1; y++) if (hit[(y - y0) * W + x - x0]) out2.push({ k: `${x}/${y}`, x, y, lat: lat(y), lon: lon(x) });
  return out2;
}
var netOf = (c) => {
  const o = [`12/${c.x}/${c.y}`];
  for (let i = 0; i < 4; i++) for (let j = 0; j < 4; j++) o.push(`14/${c.x * 4 + i}/${c.y * 4 + j}`);
  return o;
};
var overview = () => {
  const o = [];
  for (let z = 0; z <= 8; z++) for (let x = X(5.5, z); x <= X(15.5, z); x++) for (let y = Y(55.2, z); y <= Y(47.1, z); y++) o.push(`${z}/${x}/${y}`);
  return o;
};

// src/lands.txt
var lands_default = "bw|Baden-W\xFCrttemberg|965 4978 -1 -9 3 -1 5 4 1 -4 7 4 4 -2 -1 -5 5 -5 -5 -5 4 -1 1 3 4 1 -1 -2 2 0 1 -8 8 0 5 6 3 -1 -1 -3 4 1 -3 -7 4 0 3 -5 -5 -1 1 -3 -2 -1 4 -1 1 -5 -4 -3 2 0 -1 -5 13 -6 -5 -4 5 -1 0 -5 10 -1 0 -3 11 -6 -3 -3 3 -2 0 -3 -3 -1 2 -4 -4 -3 9 -9 -9 -2 3 3 -3 0 -6 -4 -1 4 -7 1 -2 -4 7 -6 -3 0 2 -8 -9 -1 1 -2 -6 -3 -5 -1 -2 2 -7 -2 0 -3 -7 -5 10 -9 2 -10 5 -9 0 -8 -6 -6 3 -2 0 -6 -3 -1 5 -5 -6 -3 5 -3 1 -8 -5 0 -1 -4 -1 4 -4 1 -6 -4 -12 3 -9 -7 -9 0 -4 -3 -8 2 -4 5 -14 1 -29 16 -4 -1 15 -7 3 -5 1 -2 -6 -2 -6 5 -11 5 2 -2 -7 0 7 -3 -7 -4 -6 0 -3 2 2 3 -5 1 -1 2 -4 -2 4 -2 -1 -2 -7 2 0 7 -4 -1 -3 5 -3 -4 -1 3 -5 1 1 -2 -11 -2 -7 -9 7 -4 13 4 3 -3 -3 0 -2 -5 -6 4 -6 -3 4 -2 -12 -2 -5 0 -4 4 -9 2 -11 -7 -13 0 -2 -1 -5 4 -7 0 -3 -3 -12 -2 -4 2 5 1 -1 2 -6 -1 -10 12 4 4 -2 4 3 10 6 9 -5 7 1 8 9 10 2 8 6 3 -2 7 8 11 0 8 15 13 1 4 12 4 11 16 10 4 6 10 3 13 10 7 -4 3 4 3 1 3 -3 -1 -1 1 5 5 -6 1 2 2 -5 8 1 4 4 0 9 -7 3 0 4 3 -3 6 10 2 -2 -5 5 -6 10 1 0 -3 7 1 -2 -4 -2 2 -3 -1 1 -4 -4 -2 6 -2 4 5 6 1 -1 5 10 0 2 3 6 -2 -4 3 2 3 15 1 5 7 11 -1 1 6 -3 2 -1 -3 -2 0 -2 2 4 1 -8 1 3 0 -2 3 13 2 2 -2 4 2 6 -5 0 4 8 0/871 4772 1 -2 -6 0 1 2 4 0\nby|Bayern|1013 5055 7 0 3 -4 10 -2 8 -7 -2 -3 7 1 3 -5 4 1 8 -3 0 -10 5 0 6 -3 1 5 10 -2 3 2 -1 2 -13 5 0 4 11 3 11 0 6 -5 0 2 4 -2 7 2 5 -3 -2 -4 5 -2 1 2 5 -2 3 10 -3 11 7 1 3 3 8 -1 -1 -6 3 -3 3 1 0 -3 4 0 0 -3 7 3 4 -1 16 3 4 -3 11 4 4 -4 0 -4 15 -4 1 -3 -5 -2 11 -6 0 -9 6 -2 0 -3 6 0 11 -7 6 0 -1 -5 7 -1 -5 -9 -3 0 0 -5 -7 -3 4 -5 9 -2 0 -6 3 -1 3 -8 6 -1 -2 -5 3 -5 10 -3 2 -5 10 -1 0 1 7 0 8 -4 1 -4 6 -3 2 -4 6 -3 0 -3 6 -3 6 1 10 -7 2 -7 -2 0 10 -4 1 3 12 -2 2 -5 8 -1 11 -12 -5 -5 4 -8 -2 -5 -9 -7 -22 8 -2 -3 -4 -1 1 -4 -4 -14 -12 -7 -20 -3 -13 -6 -9 -2 -12 -8 25 -27 -9 -12 5 -2 8 1 7 -8 -4 -3 1 -2 -3 -1 0 -9 -4 -2 -21 9 -2 2 5 4 -6 3 1 3 -17 0 -3 -5 -7 0 -7 7 -18 -2 -1 6 -8 -4 4 -10 -18 1 -1 1 -16 -2 0 -2 -22 2 -6 -9 -14 0 -5 -4 3 -2 -8 0 -7 -6 -5 0 3 4 -10 -1 -4 -2 -13 0 -5 8 -7 0 6 4 -4 2 -11 -2 -8 4 -9 1 -4 -3 -11 2 3 3 -5 0 0 -9 3 -1 1 -6 -3 -1 -1 -4 -4 0 -4 -7 -12 -4 -7 0 7 10 0 2 -2 -1 -3 1 -2 -2 -4 0 -2 -2 -3 6 2 1 0 4 -5 3 -4 0 -4 3 1 3 -5 -2 -4 2 -1 -2 -6 2 1 4 -5 1 -3 -6 -5 0 -8 4 5 3 10 0 8 7 12 -3 6 4 4 -1 1 -4 1 4 5 0 -1 8 -5 3 6 3 -5 5 3 1 0 6 -3 2 6 6 0 8 -5 9 -2 10 -10 9 7 5 0 3 7 2 2 -2 5 1 6 3 -1 2 9 1 -2 8 3 0 -7 6 2 4 7 -1 1 -4 6 4 3 0 -3 -3 9 2 -9 9 4 3 -2 4 3 1 0 3 -3 2 3 3 -11 6 0 3 -10 1 0 5 -5 1 5 4 -13 6 1 5 -2 0 4 3 -1 5 -4 1 2 1 -1 3 5 1 -3 5 -4 0 3 7 -4 -1 1 3 -3 1 -5 -6 -6 -1 -4 2 0 9 -4 -1 -1 -3 -4 1 5 6 -7 12 -7 -5 -2 4 -6 -4 -3 2 3 9 -9 -1 0 -4 -6 5 -4 -2 -2 2 -5 -2 -2 1 -6 -1 2 -3 -3 0 8 -1 -4 -1 3 -2 3 3 2 -4 -1 -4 -11 1 -7 -8 -11 0 -6 2 4 5 -1 4 4 1 2 5 -4 1 3 4 -4 -1 -1 5 -3 -1 1 2 -3 0 -2 14 4 0 -2 5 -5 1 3 6 11 2 3 -1 0 -3 7 6 14 -2 4 -5 10 1 1 8 -3 0 0 7 8 -2 8 1 -2 2 1 2 9 4 1 11 5 0 8 -2 8 2 11 12 4 2 2 -1\nbe|Berlin|1316 5259 6 -1 1 5 4 -1 2 4 2 0 1 -3 5 -1 3 3 7 0 -1 1 2 2 5 -4 -2 -5 15 -6 -4 -6 3 1 11 -3 -2 -5 -4 -1 -4 -5 -1 4 -4 -1 -1 3 -11 -1 -1 3 -5 -1 0 -3 -8 3 -3 -1 -7 2 -11 -3 -5 3 9 9 -6 1 4 7\nbb|Brandenburg|1388 5350 4 -8 8 1 6 -2 6 3 12 -1 0 -6 -14 -11 16 0 6 5 8 2 4 -5 -7 -10 2 -4 -3 -7 -22 -11 2 -8 -4 -4 22 -8 13 -10 17 -8 -4 -5 3 -3 -9 -6 -1 -4 5 -9 -1 -2 13 -5 -3 -12 7 -5 -6 -16 -9 -7 1 -3 5 -1 1 -7 8 -6 0 -7 -3 -2 -2 2 -2 -5 -6 -1 -4 3 -4 -2 -13 -1 -6 -4 -5 3 -14 2 1 -2 -7 -3 2 -2 -6 0 3 -3 -6 -8 -5 3 -19 -4 -16 1 -1 2 -5 -2 -2 3 -12 5 -2 -3 -6 2 -3 -4 -3 0 1 -1 -6 1 -1 3 -3 0 4 9 -3 4 -4 0 1 4 -4 2 -3 -1 -4 4 14 7 -6 13 2 2 -11 0 1 3 -8 0 -1 3 -4 0 -7 0 0 4 -6 -1 -12 5 -5 -3 -8 0 -7 5 -4 -2 -16 9 -6 7 3 4 5 1 -5 3 7 9 -3 2 2 4 -3 1 6 7 -6 0 -4 4 -3 -3 -3 1 1 3 -4 -1 4 5 -1 5 7 0 -1 6 -4 3 2 6 4 2 -2 6 -4 2 -7 -2 0 4 -1 -2 -9 2 -5 -2 -13 3 -2 2 2 3 -10 4 -6 -2 0 3 -6 1 1 3 -12 0 -6 4 -11 -3 -8 7 13 -1 0 3 14 -2 4 4 -1 5 7 3 6 0 3 -3 10 1 -3 3 7 0 3 2 5 0 8 3 2 7 7 -3 4 2 1 -2 6 1 3 -3 14 -2 5 -5 22 0 1 -3 8 0 -2 -3 3 -1 8 2 3 -3 10 2 -3 -2 3 -1 13 5 1 3 6 1 5 -4 2 4 5 3 6 -1 5 -3 3 6 4 -1 2 3 3 0 2 8 7 1 2 3 7 4 7 -1 5 3 -5 1 1 5 3 -4 6 -2\nhb|Bremen|899 5313 -4 -1 4 -2 -3 -1 2 -4 -4 -3 -7 2 0 -1 -5 -1 -5 4 -4 -2 -8 7 -2 6 -11 3 -3 3 11 -1 -1 -3 4 1 4 -2 16 -1 3 -3 9 2 4 -3\nhh|Hamburg|1007 5372 13 2 -6 -5 9 -6 -3 -1 1 -3 -5 0 -1 -3 16 -11 3 1 -9 -6 -7 1 -9 5 -4 1 -5 -4 -6 1 -3 -2 1 4 -2 1 -4 -3 -10 8 1 5 -5 0 4 7 7 -4 8 6 8 0 1 3 7 0 0 3\nmv|Mecklenburg-Vorpommern|1252 5448 3 -2 11 -2 30 0 -16 -3 -13 1 -1 -1 6 -1 -3 -2 3 2 0 -3 5 0 2 3 2 -5 7 2 2 3 12 4 1 -4 6 -3 -1 -2 3 -7 7 -1 -4 -2 4 2 4 -3 7 0 6 -6 -3 -2 10 2 -4 -4 3 2 5 -7 4 0 -1 3 23 4 -2 -1 11 -5 -2 -5 -5 -2 17 -11 -9 -5 7 1 5 3 -3 8 6 0 -1 -6 2 3 6 -2 1 6 -2 2 -3 -1 -3 5 -6 0 1 -2 -6 -4 2 4 -2 1 -9 -3 4 8 -6 6 5 2 7 -8 14 -5 21 -12 -3 -1 3 -5 -18 0 -5 -2 -9 -1 -9 2 23 -10 14 -2 5 2 5 -2 -6 -4 5 0 2 -7 3 -1 -2 -8 8 -8 4 -13 -10 -2 -6 -5 -16 0 14 11 0 6 -12 1 -6 -3 -6 2 -8 -1 -4 8 -6 2 -3 4 -1 -5 5 -1 -5 -3 -7 1 -7 -4 -2 -3 -7 -1 -4 -8 -3 -3 -4 1 -3 -6 -5 3 -6 1 -5 -3 -2 -4 -5 4 -6 -1 -1 -3 -13 -5 -3 1 3 2 -10 -2 -3 3 -8 -2 -3 1 2 3 -8 0 -1 3 -22 0 -5 5 -14 2 -3 3 -6 -1 -1 2 -4 -2 -7 3 -2 -7 -8 -3 -5 0 -3 -2 -7 0 3 -3 -8 -1 -5 3 -6 0 -9 -4 3 -4 -4 -4 -14 2 -1 -3 -12 1 -3 2 -5 0 1 4 -13 5 -8 10 -7 2 -8 -4 -13 7 -11 -1 4 10 5 -1 2 3 11 3 0 6 5 -1 5 2 3 9 -19 7 -2 9 3 4 11 5 2 -3 6 1 -7 1 0 4 15 5 14 1 3 -4 5 0 0 -5 8 3 11 -6 3 7 -4 -1 0 4 -1 -4 -4 1 -1 3 11 2 -2 -5 2 0 3 6 5 0 1 3 4 2 -2 2 -7 -5 3 5 12 5 17 0 24 3 0 -3 3 0 2 2 -4 1 24 12 18 18/1317 5445 -5 -1 6 5 5 0 -2 -3 6 2 -4 1 0 2 -7 -1 -2 5 12 0 5 -4 -1 4 5 3 -1 -3 4 1 3 -7 4 -2 6 1 -1 7 -10 2 -3 4 -4 -3 -9 -2 4 9 -5 -3 0 -3 -7 -3 9 10 18 2 0 -2 -5 -2 4 -6 21 1 5 -3 -1 -4 -10 -6 4 -6 6 0 10 -6 -5 -3 1 -4 -4 1 1 2 -5 0 5 3 -9 -1 7 3 -7 -2 -3 2 -7 -1 -6 0 2 -2 -8 -5 0 1 -4 -1 1 -2 1 1 5 -1 -3 -3 -10 3 3 0 2 3 -2 -2 -5 -1 -7 2 -1 3 -5 -2 1 2 3 0 -7 3 2 4 13 1 -5 5 -5 -1 1 3/1314 5461 2 -3 -2 2 -3 -2 1 -4 -6 -8 0 3 4 10 4 2/1305 5446 -1 -2 -7 0 8 2\nni|Niedersachsen|868 5389 8 -5 12 -1 14 1 8 2 0 2 19 -1 13 -12 9 -5 4 -8 12 -4 10 -1 -1 -5 10 -8 4 3 2 -2 -1 -3 3 2 4 -1 7 4 13 -6 7 -1 8 4 25 -7 13 1 13 -7 9 4 6 -2 8 -10 13 -5 -1 -4 8 -1 6 -7 13 2 14 -5 -4 -4 -5 1 0 -6 -19 -7 -28 4 -5 0 -5 -6 -17 0 3 -13 3 0 9 -11 6 1 -5 -5 8 -8 -6 0 -1 -3 14 -9 -2 -2 -7 -1 5 -3 -3 -2 8 -6 -7 -3 0 -2 5 -1 -2 -4 -10 -2 2 -5 -28 -1 -4 0 -2 -4 -7 0 10 -5 -5 -2 5 -4 -8 -5 0 -7 5 -2 8 -12 -7 -2 2 -6 -5 2 -9 -3 -8 4 -6 0 -3 -7 -11 -5 -4 1 -2 -4 -4 0 2 -1 -6 1 -3 -2 -2 2 -11 -6 -3 4 -5 0 1 -4 -5 4 -2 -3 -9 -2 3 -5 3 2 -4 -4 -12 3 -5 3 3 4 6 2 -1 5 -5 5 4 1 -2 3 4 -1 4 3 -6 6 -13 -1 0 3 -12 -1 3 5 -2 6 6 3 -1 5 3 2 -13 -1 1 4 -7 4 0 4 -9 -1 0 11 -5 2 1 4 -14 1 -2 6 6 -2 -1 4 4 1 -12 5 16 12 -2 4 4 4 -5 2 -4 0 -11 -10 -8 -1 -15 1 -1 10 -5 3 -9 -3 -5 1 -8 -6 -13 1 1 -5 13 -5 3 -4 -2 -11 7 -2 -11 -5 -1 -3 -13 2 -7 -6 -17 0 -6 -3 -5 1 -3 4 12 3 -1 4 3 0 -13 4 5 8 -2 3 6 0 -5 6 -13 0 -9 3 -3 6 -8 2 -3 -5 3 -1 -2 -4 -6 -1 -23 -11 -14 1 -9 -3 -4 5 5 9 -7 9 -6 -3 -19 2 -5 2 -3 8 9 1 -5 2 2 6 14 1 17 -2 4 21 17 15 0 10 -3 2 6 4 -1 4 -1 3 -6 1 4 9 -22 1 -3 2 5 15 -2 2 7 -1 3 1 -4 5 7 5 16 5 21 -1 26 4 23 0 2 -7 7 0 -1 -1 7 -8 -1 -4 -10 0 1 -5 18 -6 7 7 0 5 -9 0 4 9 6 1 6 -5 13 -1 4 -3 -4 -3 5 2 -9 17 8 14 5 5 7 1/850 5393 2 -1 -3 -1 1 2/801 5379 1 -5 -3 3 2 2/790 5379 7 -2 -9 2 -1 -2 -2 2 5 0/771 5378 10 -1 -13 -2 3 3/757 5376 6 -1 -16 -2 1 2 9 1/739 5373 4 0 -4 -1 -3 1 3 0/732 5372 -15 -2 -3 1 4 1 14 0/690 5365 -2 -2 -2 1 4 1/676 5362 5 -2 -9 -2 3 -2 -3 0 -6 2 -2 3 12 1\nnw|Nordrhein-Westfalen|867 5253 3 -3 1 -10 3 -1 20 1 11 10 8 -2 -3 -4 3 -3 -4 -5 -6 -2 -7 -6 12 -5 -4 -1 1 -4 -6 2 3 -7 5 2 9 -3 -2 -3 5 -2 -1 -9 3 -2 7 1 0 -4 7 -4 -1 -4 13 1 -3 -2 1 -5 -7 -5 3 -4 -3 -5 7 0 -11 -4 4 -2 -6 -8 -8 -2 -1 -3 -12 -2 0 5 -7 3 -13 -4 3 -5 3 0 -1 -4 -26 -2 -3 -3 -4 0 -6 -6 3 -3 14 2 4 -7 -7 -7 2 -2 -19 -1 -2 -6 3 -3 -8 -5 0 -5 -5 -1 -4 -4 -10 2 -15 -9 5 -5 -3 -5 -10 1 0 3 -8 4 0 8 -14 3 2 5 -5 1 -6 -2 3 -7 -11 -3 3 -3 -3 -2 -22 -6 -6 1 -2 -8 -10 -2 -4 0 -1 3 -6 -6 -4 1 -2 -2 -3 2 -15 -7 0 -7 -4 -1 -7 3 -5 -2 6 -11 -10 -2 -4 3 -3 -2 -3 4 -16 -5 1 3 -7 2 1 -6 -6 6 3 7 -4 4 -11 1 -5 5 11 7 -11 0 0 4 -5 5 -9 2 -2 5 -5 2 2 1 5 0 -1 4 5 0 1 7 -6 1 1 5 -13 0 -3 7 6 1 4 -3 5 6 15 6 -3 2 5 2 -10 -1 -1 6 15 13 0 3 -1 12 -13 9 3 5 -8 2 1 4 -9 2 4 3 -4 5 11 4 10 -1 -6 4 5 2 5 -4 8 1 2 -3 11 -2 -2 4 8 -2 21 7 5 -2 10 7 0 3 -14 4 0 3 4 1 3 4 11 1 12 10 16 4 14 -1 23 11 6 1 2 4 -3 1 3 5 8 -2 3 -6 9 -3 13 0 5 -6 -6 0 2 -3 -5 -8 13 -4 -3 0 1 -4 -12 -3 3 -4 7 -1 4 3 17 0 7 6 13 -2 1 3 11 5 -7 2 2 11 -3 4 -13 5 -1 5 13 -1 8 6 5 -1 11 3\nrp|Rheinland-Pfalz|780 5094 5 -1 -2 -5 14 -3 0 -8 8 -4 0 -3 7 0 2 -9 3 -2 -3 -5 -8 2 -5 -3 -1 -5 3 -3 -5 -4 10 -4 6 -10 -1 -1 -8 1 3 -4 -3 -2 -4 2 -9 -3 -2 -3 5 -3 -1 -4 -7 3 -2 -5 -4 1 -2 -4 8 -4 2 -4 10 0 20 6 7 0 9 -7 4 -14 4 -5 6 0 -4 -5 -9 -3 7 -10 -1 -4 5 -8 -2 -2 6 -1 -5 -5 1 -1 3 1 -1 -3 -4 -3 4 -3 -10 -6 -3 -14 -12 -13 -15 2 -15 7 -7 -3 -7 3 -7 -2 -9 1 -1 2 -10 3 -4 7 -5 -1 1 2 -10 -1 -5 4 1 5 2 -1 1 4 5 1 2 8 -4 -1 -1 2 -7 1 1 2 -4 2 5 4 -2 3 2 3 -3 0 -1 5 -5 -2 -4 4 -9 -1 -6 5 -4 -2 1 1 -6 0 0 -2 -7 -1 -3 -2 -2 1 -13 -6 -4 1 -4 -3 -4 2 -7 -1 -12 2 -2 2 6 5 0 5 10 5 1 9 -12 1 -5 3 -5 -1 0 3 -7 2 -2 6 -3 2 -3 -2 -3 4 -3 7 2 6 3 2 0 3 4 2 -2 5 11 3 2 5 12 0 -4 6 8 -2 -1 -3 16 5 3 -4 3 2 4 -3 10 2 -6 12 5 1 7 -3 4 1 -2 6 4 1 0 2 8 1 5 4 3 -2 2 2 4 -1 6 6 1 -3 12 2 4 8 6 -1 22 6 3 2 -3 3 11 3 -3 7 6 2\nsl|Saarland|704 4964 5 -4 9 1 4 -4 5 2 1 -5 3 0 -2 -3 2 -3 -5 -4 4 -2 -1 -2 7 -1 1 -2 4 1 -2 -9 -5 0 -5 -4 7 -10 -7 -3 -4 1 -5 -1 -12 3 -2 -4 -3 8 -11 3 -8 -1 2 -3 -3 -3 -9 1 -7 12 -10 7 3 2 -6 3 0 3 -11 4 -8 -1 2 9 13 -2 7 1 4 -2 4 3 4 -1 13 6 2 -1 3 2 7 1 0 2 6 0 -1 -1 5 1\nsn|Sachsen|1288 5167 0 -2 3 1 0 -1 5 -1 6 3 8 -6 3 1 4 -2 -1 -4 4 0 3 -4 -4 -9 3 0 1 -3 6 -1 -1 1 3 0 3 4 6 -2 2 3 12 -5 2 -3 5 2 1 -2 16 -1 19 4 5 -3 6 8 -3 3 6 0 -2 2 7 3 -1 2 14 -2 5 -3 6 4 13 1 4 2 4 -3 6 1 2 5 5 -8 19 -3 4 -5 0 -9 6 -4 1 -7 -3 -3 -3 -13 -8 -13 -8 -6 -1 -6 -10 0 0 1 -10 1 4 8 -9 -1 4 7 -10 3 0 3 -1 -3 -4 1 -5 -2 -5 2 -3 0 -3 2 -4 -8 15 -3 -3 -5 -12 0 -4 -4 -15 -5 -11 0 0 -1 -5 -1 0 -4 -5 -2 -16 0 -2 1 -12 -2 -2 -7 -6 -4 -10 4 -4 -6 -4 0 -1 1 -3 0 -5 -9 -17 1 0 -6 -5 -4 -4 0 -11 5 -2 -3 -5 1 -5 -4 -9 2 -10 -2 -3 -5 -8 -3 0 -2 -5 -2 -3 -10 -5 0 0 5 -5 2 2 3 -6 0 0 4 -7 -1 -14 5 0 3 -9 6 5 2 2 -1 1 3 -4 4 -4 -1 -1 3 5 1 0 3 6 4 4 0 1 -7 4 0 1 2 8 0 -2 1 1 4 4 -1 1 3 7 -1 5 3 0 3 -4 0 -2 3 1 2 -4 0 2 3 4 0 -4 4 10 1 3 3 6 -1 4 5 16 1 2 2 -5 7 -3 -1 -5 1 1 3 -3 -1 0 5 -4 0 -1 2 -5 -2 -7 4 -5 -2 -7 2 2 2 -4 1 1 4 -3 0 3 4 -6 10 4 1 1 3 -3 2 2 4 -4 4 5 3 -1 3 5 5 19 1 1 3 5 -2 9 3 6 0 5 4 9 -2 5 4 4 -1\nst|Sachsen-Anhalt|1163 5302 6 -2 0 -3 6 2 10 -4 -2 -3 2 -2 13 -3 5 2 9 -2 1 2 0 -4 7 2 4 -2 2 -6 -4 -2 -2 -6 4 -3 1 -6 -7 0 1 -5 -4 -5 4 1 -1 -3 3 -1 3 3 4 -4 6 0 -6 -7 3 -1 -2 -4 3 -2 -7 -9 5 -3 -5 -1 -3 -4 6 -7 16 -9 5 2 6 -5 8 0 5 3 12 -5 6 1 0 -4 11 0 1 -3 8 0 -1 -3 11 0 -2 -2 6 -13 -16 -8 -2 3 -6 -3 -12 4 -5 -4 -9 2 -5 -4 -6 0 -9 -3 -5 2 -1 -3 -19 -1 -4 -4 0 -4 -5 -3 4 -4 0 -9 -4 -1 6 -10 -3 -4 3 0 -1 -4 4 -1 -2 -2 7 -2 -4 -5 4 0 -7 -9 -4 3 -1 -2 -8 2 -8 -1 0 2 -4 1 1 2 -11 4 -12 -2 -9 7 -5 -1 -4 2 -3 -2 -8 1 0 8 -10 3 11 8 -8 4 0 4 -5 0 -2 3 -8 -1 -3 1 -7 -1 -7 3 -9 -1 2 1 -4 0 0 5 -3 2 1 4 -6 4 5 2 -1 2 -22 2 -8 12 -5 2 0 7 8 5 -5 4 5 2 -7 2 -2 4 6 -1 2 4 4 0 28 1 -2 5 10 2 2 4 -5 1 0 2 7 3 -8 6 3 2 -5 3 7 1 2 2 -14 9 1 3 6 0 -8 8 5 5 -6 -1 -9 11 -3 0 -3 13 17 0 5 6 5 0 28 -4 19 7 1 6 4 -1 8 5 -1 -2\nsh|Schleswig-Holstein|1107 5453 16 -2 5 -5 3 -6 -12 2 -1 -2 -9 1 0 4 -7 -1 3 -1 -4 1 1 5 5 4/842 5506 4 -1 -6 0 4 -3 -9 -5 2 -7 6 -2 8 0 -9 -3 -5 3 -4 -1 -2 0 -1 -1 3 0 -4 -3 1 -9 -2 1 2 16 12 15/852 5488 12 3 9 -1 8 2 4 -3 13 1 7 -3 17 -1 6 -6 7 0 6 4 3 -5 2 3 15 6 -1 -5 19 -3 5 -4 7 0 0 4 5 -2 7 -11 -5 3 -4 -3 -1 -4 -16 -5 -6 -6 -8 -1 0 2 -8 -2 3 -1 -1 -2 1 2 4 1 9 -2 -1 2 5 4 19 7 1 5 8 0 0 -12 -6 -5 -13 -3 3 -2 26 4 7 -3 -3 -3 2 -4 -4 -2 -2 -6 5 2 0 3 5 5 9 3 28 -8 10 -6 9 1 14 7 10 -1 10 2 -5 -4 -2 0 3 -15 -21 -11 -8 1 -5 -5 4 -5 9 -1 1 -7 7 -1 -6 -1 -2 3 -11 -5 -3 -4 2 -9 4 0 1 -3 14 -4 -3 -9 -5 -2 -5 1 0 -6 -11 -3 -2 -3 -5 1 -2 -8 -4 -2 -26 7 2 2 -3 0 -9 7 -5 0 -1 6 5 0 -1 3 3 1 -9 6 6 4 -2 2 -6 -3 -4 1 -1 -4 -7 0 -1 -3 -8 0 -8 -6 -7 4 -4 -7 -5 1 -12 4 -4 8 -9 5 -13 12 -34 3 -13 12 6 3 8 -1 3 2 -6 7 -7 -1 -5 6 3 7 6 1 5 5 -9 -4 -2 2 1 -3 -3 3 -17 -2 -7 4 2 5 4 -2 5 2 -8 1 0 2 26 1 15 7 -4 5 -7 -6 -10 1 0 3 6 3 2 6 -8 1 3 1 -2 4 -13 8 0 4 -8 7 0 3 -9 1/871 5469 0 -2 -3 0 3 2/869 5456 -2 -7 -5 0 -3 4 10 3/866 5466 -1 -2 -10 -2 -1 2 12 2/854 5476 6 -4 -3 -4 -17 3 2 3 12 2/855 5458 3 -1 -3 -1 -4 1 4 1/848 5448 5 -5 -4 -2 -4 4 3 3/848 5455 2 -2 -3 -3 1 5/848 5458 2 -2 -4 0 2 2/836 5471 -2 -2 5 -7 -3 -1 -7 6 7 4\nth|Th\xFCringen|1077 5164 17 -3 -5 -3 6 -4 -1 -4 3 -2 0 -5 4 0 -2 -1 9 1 7 -3 7 1 3 -1 8 1 2 -3 5 0 0 -4 8 -4 -11 -8 10 -3 2 -2 -4 -3 4 -4 8 2 5 -2 5 1 9 -7 12 2 11 -4 -1 -2 4 -1 0 -2 8 1 8 -2 1 2 4 -3 8 7 -1 2 -4 0 4 5 5 2 7 -4 5 2 1 -2 4 0 0 -5 3 1 -1 -3 5 -1 3 1 5 -8 -2 -1 -16 -1 -4 -5 -6 1 -3 -3 -10 -1 4 -4 -4 0 -2 -3 4 0 0 -5 5 0 0 -3 -5 -3 -7 1 -1 -3 -4 2 -1 -5 2 -1 -8 0 -3 -2 -3 1 0 6 -4 0 -6 -4 0 -3 -5 -1 1 -3 4 1 4 -4 -2 -1 1 -2 -2 1 -5 -2 4 -2 -6 -3 -5 -1 1 1 -5 2 -15 -3 -4 1 -7 -3 0 3 -4 0 0 3 -3 -1 -3 3 1 6 -8 1 -3 -3 -7 -1 0 -3 3 -8 -3 -10 -5 2 -1 -2 -5 2 2 4 -5 3 -7 -2 -4 2 0 -2 -6 5 -11 0 -11 -3 0 -4 13 -5 1 -2 -3 -2 -10 2 0 -5 -7 3 -4 -1 -1 11 -8 3 -4 -1 -3 5 -7 -1 2 3 -8 7 -10 2 -3 4 -6 -1 -3 2 -7 -4 2 4 -2 5 5 1 -4 6 -10 -1 0 -4 -8 1 7 10 -2 2 4 2 -1 4 7 1 0 4 4 2 -5 3 -3 -1 1 3 -4 -1 0 2 12 0 -5 3 2 3 16 -1 0 4 -5 2 3 6 -6 2 5 1 4 -3 3 6 -10 4 -6 1 -2 5 -9 1 -5 8 13 7 2 -2 3 2 6 -1 -2 1 4 0 2 4 4 -1 6 2 7 5 1 5 6 0 8 -4 9 3 5 -3 -2 7 13 2";

// src/hessen.ts
var HESSEN = [[9.5, 51.63], [9.63, 51.64], [9.69, 51.58], [9.59, 51.52], [9.64, 51.47], [9.65, 51.42], [9.57, 51.39], [9.56, 51.35], [9.73, 51.3], [9.77, 51.34], [9.74, 51.32], [9.71, 51.37], [9.82, 51.42], [9.87, 51.38], [9.86, 51.42], [9.91, 51.42], [9.97, 51.29], [10.06, 51.28], [10.08, 51.23], [10.24, 51.19], [10.21, 51.12], [10.17, 51.15], [10.12, 51.14], [10.18, 51.12], [10.15, 51.06], [10.22, 51.03], [10.16, 51], [10.04, 51.01], [10.02, 50.98], [10.07, 50.95], [9.95, 50.95], [9.95, 50.93], [9.99, 50.94], [9.98, 50.91], [10.01, 50.92], [10.06, 50.89], [10.02, 50.87], [10.02, 50.83], [9.95, 50.82], [9.96, 50.78], [9.92, 50.76], [9.94, 50.74], [9.87, 50.64], [9.95, 50.63], [9.95, 50.67], [10.05, 50.68], [10.09, 50.63], [10.04, 50.61], [10.06, 50.56], [10.04, 50.49], [9.96, 50.43], [9.85, 50.4], [9.76, 50.42], [9.74, 50.3], [9.65, 50.27], [9.64, 50.25], [9.66, 50.23], [9.5, 50.24], [9.5, 50.17], [9.53, 50.17], [9.52, 50.09], [9.42, 50.08], [9.38, 50.13], [9.24, 50.15], [9.17, 50.09], [9.17, 50.12], [9.14, 50.13], [9.02, 50.09], [9, 50.05], [9.05, 50.04], [9.07, 49.99], [9.03, 49.99], [9.05, 49.85], [9.1, 49.84], [9.11, 49.79], [9.15, 49.8], [9.12, 49.76], [9.16, 49.75], [9.1, 49.69], [9.11, 49.65], [9.07, 49.62], [9.11, 49.58], [9.09, 49.55], [9.13, 49.52], [8.95, 49.51], [8.96, 49.46], [8.82, 49.4], [8.83, 49.48], [8.88, 49.47], [8.9, 49.51], [8.73, 49.52], [8.68, 49.58], [8.7, 49.63], [8.6, 49.61], [8.63, 49.55], [8.56, 49.52], [8.39, 49.62], [8.36, 49.69], [8.49, 49.77], [8.43, 49.77], [8.39, 49.82], [8.4, 49.85], [8.35, 49.88], [8.35, 49.96], [8.28, 50.02], [8.19, 50.03], [7.89, 49.97], [7.79, 50.05], [7.87, 50.13], [7.94, 50.1], [7.95, 50.14], [7.9, 50.17], [7.92, 50.2], [8.01, 50.23], [8.05, 50.21], [8.08, 50.23], [8.05, 50.27], [8.14, 50.27], [8.08, 50.37], [7.98, 50.41], [8.03, 50.45], [8, 50.48], [8.01, 50.53], [8.06, 50.56], [8.16, 50.55], [8.17, 50.6], [8.12, 50.68], [8.18, 50.74], [8.13, 50.79], [8.28, 50.88], [8.38, 50.86], [8.47, 50.91], [8.47, 50.96], [8.55, 51.01], [8.52, 51.04], [8.54, 51.1], [8.73, 51.11], [8.71, 51.13], [8.78, 51.2], [8.75, 51.26], [8.6, 51.25], [8.57, 51.29], [8.7, 51.37], [8.96, 51.39], [8.97, 51.43], [8.94, 51.43], [8.91, 51.48], [8.99, 51.51], [9.11, 51.5], [9.11, 51.44], [9.23, 51.46], [9.38, 51.59], [9.34, 51.61], [9.49, 51.66], [9.5, 51.63]];

// src/lands.ts
var LAND = [{ id: "he", name: "Hessen", rings: [HESSEN] }, ...lands_default.trim().split("\n").map((l) => {
  const [id2, name, r] = l.split("|");
  return { id: id2, name, rings: r.split("/").map((s) => {
    const n = s.split(" ").map(Number), o = [];
    let x = 0, y = 0;
    for (let i = 0; i < n.length; i += 2) o.push([(x += n[i]) / 100, (y += n[i + 1]) / 100]);
    return o;
  }) };
})].sort((a, b) => a.name.localeCompare(b.name, "de"));

// src/packs.ts
var BASE = "https://exzessivemusik-dev.github.io/nomad-karten/v1/";
var packOf = (k) => {
  const [x, y] = k.split("/").map(Number);
  return { p: `${x >> 3}_${y >> 3}`, i: 2 + (x & 7) * 8 + (y & 7) };
};
function box(list) {
  const h = new TextEncoder().encode(JSON.stringify(list.map(([k, b]) => [k, b.length]))), n = list.reduce((s, x) => s + x[1].length, 4 + h.length), o = new Uint8Array(n);
  new DataView(o.buffer).setUint32(0, h.length, true);
  o.set(h, 4);
  let p = 4 + h.length;
  for (const [, b] of list) {
    o.set(b, p);
    p += b.length;
  }
  return o;
}
var V2 = BASE.replace("v1/", "v2/");
var ROOTS = ["nomad-karten/", "nomad-karten-2/", "nomad-karten-3/", "nomad-karten-4/"].map((x) => BASE.replace("nomad-karten/v1/", x));

// node_modules/@mapbox/point-geometry/index.js
function Point(x, y) {
  this.x = x;
  this.y = y;
}
Point.prototype = {
  /**
   * Clone this point, returning a new point that can be modified
   * without affecting the old one.
   * @return {Point} the clone
   */
  clone() {
    return new Point(this.x, this.y);
  },
  /**
   * Add this point's x & y coordinates to another point,
   * yielding a new point.
   * @param {Point} p the other point
   * @return {Point} output point
   */
  add(p) {
    return this.clone()._add(p);
  },
  /**
   * Subtract this point's x & y coordinates to from point,
   * yielding a new point.
   * @param {Point} p the other point
   * @return {Point} output point
   */
  sub(p) {
    return this.clone()._sub(p);
  },
  /**
   * Multiply this point's x & y coordinates by point,
   * yielding a new point.
   * @param {Point} p the other point
   * @return {Point} output point
   */
  multByPoint(p) {
    return this.clone()._multByPoint(p);
  },
  /**
   * Divide this point's x & y coordinates by point,
   * yielding a new point.
   * @param {Point} p the other point
   * @return {Point} output point
   */
  divByPoint(p) {
    return this.clone()._divByPoint(p);
  },
  /**
   * Multiply this point's x & y coordinates by a factor,
   * yielding a new point.
   * @param {number} k factor
   * @return {Point} output point
   */
  mult(k) {
    return this.clone()._mult(k);
  },
  /**
   * Divide this point's x & y coordinates by a factor,
   * yielding a new point.
   * @param {number} k factor
   * @return {Point} output point
   */
  div(k) {
    return this.clone()._div(k);
  },
  /**
   * Rotate this point around the 0, 0 origin by an angle a,
   * given in radians
   * @param {number} a angle to rotate around, in radians
   * @return {Point} output point
   */
  rotate(a) {
    return this.clone()._rotate(a);
  },
  /**
   * Rotate this point around p point by an angle a,
   * given in radians
   * @param {number} a angle to rotate around, in radians
   * @param {Point} p Point to rotate around
   * @return {Point} output point
   */
  rotateAround(a, p) {
    return this.clone()._rotateAround(a, p);
  },
  /**
   * Multiply this point by a 4x1 transformation matrix
   * @param {[number, number, number, number]} m transformation matrix
   * @return {Point} output point
   */
  matMult(m) {
    return this.clone()._matMult(m);
  },
  /**
   * Calculate this point but as a unit vector from 0, 0, meaning
   * that the distance from the resulting point to the 0, 0
   * coordinate will be equal to 1 and the angle from the resulting
   * point to the 0, 0 coordinate will be the same as before.
   * @return {Point} unit vector point
   */
  unit() {
    return this.clone()._unit();
  },
  /**
   * Compute a perpendicular point, where the new y coordinate
   * is the old x coordinate and the new x coordinate is the old y
   * coordinate multiplied by -1
   * @return {Point} perpendicular point
   */
  perp() {
    return this.clone()._perp();
  },
  /**
   * Return a version of this point with the x & y coordinates
   * rounded to integers.
   * @return {Point} rounded point
   */
  round() {
    return this.clone()._round();
  },
  /**
   * Return the magnitude of this point: this is the Euclidean
   * distance from the 0, 0 coordinate to this point's x and y
   * coordinates.
   * @return {number} magnitude
   */
  mag() {
    return Math.sqrt(this.x * this.x + this.y * this.y);
  },
  /**
   * Judge whether this point is equal to another point, returning
   * true or false.
   * @param {Point} other the other point
   * @return {boolean} whether the points are equal
   */
  equals(other) {
    return this.x === other.x && this.y === other.y;
  },
  /**
   * Calculate the distance from this point to another point
   * @param {Point} p the other point
   * @return {number} distance
   */
  dist(p) {
    return Math.sqrt(this.distSqr(p));
  },
  /**
   * Calculate the distance from this point to another point,
   * without the square root step. Useful if you're comparing
   * relative distances.
   * @param {Point} p the other point
   * @return {number} distance
   */
  distSqr(p) {
    const dx = p.x - this.x, dy = p.y - this.y;
    return dx * dx + dy * dy;
  },
  /**
   * Get the angle from the 0, 0 coordinate to this point, in radians
   * coordinates.
   * @return {number} angle
   */
  angle() {
    return Math.atan2(this.y, this.x);
  },
  /**
   * Get the angle from this point to another point, in radians
   * @param {Point} b the other point
   * @return {number} angle
   */
  angleTo(b) {
    return Math.atan2(this.y - b.y, this.x - b.x);
  },
  /**
   * Get the angle between this point and another point, in radians
   * @param {Point} b the other point
   * @return {number} angle
   */
  angleWith(b) {
    return this.angleWithSep(b.x, b.y);
  },
  /**
   * Find the angle of the two vectors, solving the formula for
   * the cross product a x b = |a||b|sin(θ) for θ.
   * @param {number} x the x-coordinate
   * @param {number} y the y-coordinate
   * @return {number} the angle in radians
   */
  angleWithSep(x, y) {
    return Math.atan2(
      this.x * y - this.y * x,
      this.x * x + this.y * y
    );
  },
  /** @param {[number, number, number, number]} m */
  _matMult(m) {
    const x = m[0] * this.x + m[1] * this.y, y = m[2] * this.x + m[3] * this.y;
    this.x = x;
    this.y = y;
    return this;
  },
  /** @param {Point} p */
  _add(p) {
    this.x += p.x;
    this.y += p.y;
    return this;
  },
  /** @param {Point} p */
  _sub(p) {
    this.x -= p.x;
    this.y -= p.y;
    return this;
  },
  /** @param {number} k */
  _mult(k) {
    this.x *= k;
    this.y *= k;
    return this;
  },
  /** @param {number} k */
  _div(k) {
    this.x /= k;
    this.y /= k;
    return this;
  },
  /** @param {Point} p */
  _multByPoint(p) {
    this.x *= p.x;
    this.y *= p.y;
    return this;
  },
  /** @param {Point} p */
  _divByPoint(p) {
    this.x /= p.x;
    this.y /= p.y;
    return this;
  },
  _unit() {
    this._div(this.mag());
    return this;
  },
  _perp() {
    const y = this.y;
    this.y = this.x;
    this.x = -y;
    return this;
  },
  /** @param {number} angle */
  _rotate(angle) {
    const cos = Math.cos(angle), sin = Math.sin(angle), x = cos * this.x - sin * this.y, y = sin * this.x + cos * this.y;
    this.x = x;
    this.y = y;
    return this;
  },
  /**
   * @param {number} angle
   * @param {Point} p
   */
  _rotateAround(angle, p) {
    const cos = Math.cos(angle), sin = Math.sin(angle), x = p.x + cos * (this.x - p.x) - sin * (this.y - p.y), y = p.y + sin * (this.x - p.x) + cos * (this.y - p.y);
    this.x = x;
    this.y = y;
    return this;
  },
  _round() {
    this.x = Math.round(this.x);
    this.y = Math.round(this.y);
    return this;
  },
  constructor: Point
};
Point.convert = function(p) {
  if (p instanceof Point) {
    return (
      /** @type {Point} */
      p
    );
  }
  if (Array.isArray(p)) {
    return new Point(+p[0], +p[1]);
  }
  if (p.x !== void 0 && p.y !== void 0) {
    return new Point(+p.x, +p.y);
  }
  throw new Error("Expected [x, y] or {x, y} point format");
};

// node_modules/@mapbox/vector-tile/index.js
var VectorTileFeature = class {
  /**
   * @param {PbfReader} pbf
   * @param {number} end
   * @param {number} extent
   * @param {string[]} keys
   * @param {(number | string | boolean)[]} values
   */
  constructor(pbf, end, extent, keys, values) {
    this.properties = /* @__PURE__ */ Object.create(null);
    this.extent = extent;
    this.type = 0;
    this.id = void 0;
    this._pbf = pbf;
    this._geometry = -1;
    this._keys = keys;
    this._values = values;
    while (pbf.pos < end) {
      const tag = pbf.readVarint();
      if (tag === 8) this.id = pbf.readVarint();
      else if (tag === 18) {
        const tagsEnd = pbf.readVarint() + pbf.pos;
        while (pbf.pos < tagsEnd) {
          const key = keys[pbf.readVarint()];
          const value = values[pbf.readVarint()];
          this.properties[key] = value;
        }
      } else if (tag === 24) this.type = /** @type {0 | 1 | 2 | 3} */
      pbf.readVarint();
      else if (tag === 34) {
        this._geometry = pbf.pos;
        pbf.skip(tag);
      } else pbf.skip(tag);
    }
  }
  loadGeometry() {
    if (this._geometry < 0) throw new Error("feature has no geometry");
    const pbf = this._pbf;
    pbf.pos = this._geometry;
    const end = pbf.readVarint() + pbf.pos;
    const lines = [];
    let line;
    let cmd = 1;
    let length = 0;
    let x = 0;
    let y = 0;
    while (pbf.pos < end) {
      if (length <= 0) {
        const cmdLen = pbf.readVarint();
        cmd = cmdLen & 7;
        length = cmdLen >> 3;
        if (length === 0) continue;
      }
      length--;
      if (cmd === 1) {
        x += pbf.readSVarint();
        y += pbf.readSVarint();
        if (line) lines.push(line);
        line = [new Point(x, y)];
      } else if (cmd === 2) {
        x += pbf.readSVarint();
        y += pbf.readSVarint();
        if (line) line.push(new Point(x, y));
      } else if (cmd === 7) {
        if (line) {
          line.push(line[0].clone());
        }
      } else {
        throw new Error(`unknown command ${cmd}`);
      }
    }
    if (line) lines.push(line);
    return lines;
  }
  bbox() {
    if (this._geometry < 0) throw new Error("feature has no geometry");
    const pbf = this._pbf;
    pbf.pos = this._geometry;
    const end = pbf.readVarint() + pbf.pos;
    let cmd = 1, length = 0, x = 0, y = 0, x1 = Infinity, x2 = -Infinity, y1 = Infinity, y2 = -Infinity;
    while (pbf.pos < end) {
      if (length <= 0) {
        const cmdLen = pbf.readVarint();
        cmd = cmdLen & 7;
        length = cmdLen >> 3;
        if (length === 0) continue;
      }
      length--;
      if (cmd === 1 || cmd === 2) {
        x += pbf.readSVarint();
        y += pbf.readSVarint();
        if (x < x1) x1 = x;
        if (x > x2) x2 = x;
        if (y < y1) y1 = y;
        if (y > y2) y2 = y;
      } else if (cmd !== 7) {
        throw new Error(`unknown command ${cmd}`);
      }
    }
    return [x1, y1, x2, y2];
  }
  /**
   * @param {number} x
   * @param {number} y
   * @param {number} z
   * @return {Feature}
   */
  toGeoJSON(x, y, z) {
    const size = this.extent * Math.pow(2, z), x0 = this.extent * x, y0 = this.extent * y, vtCoords = this.loadGeometry();
    function projectPoint(p) {
      return [
        (p.x + x0) * 360 / size - 180,
        360 / Math.PI * Math.atan(Math.exp((1 - (p.y + y0) * 2 / size) * Math.PI)) - 90
      ];
    }
    function projectLine(line) {
      return line.map(projectPoint);
    }
    let geometry;
    if (this.type === 1) {
      const points = [];
      for (const line of vtCoords) {
        points.push(line[0]);
      }
      const coordinates = projectLine(points);
      geometry = points.length === 1 ? { type: "Point", coordinates: coordinates[0] } : { type: "MultiPoint", coordinates };
    } else if (this.type === 2) {
      const coordinates = vtCoords.map(projectLine);
      geometry = coordinates.length === 1 ? { type: "LineString", coordinates: coordinates[0] } : { type: "MultiLineString", coordinates };
    } else if (this.type === 3) {
      const polygons = classifyRings(vtCoords);
      const coordinates = [];
      for (const polygon of polygons) {
        coordinates.push(polygon.map(projectLine));
      }
      geometry = coordinates.length === 1 ? { type: "Polygon", coordinates: coordinates[0] } : { type: "MultiPolygon", coordinates };
    } else {
      throw new Error("unknown feature type");
    }
    const result = {
      type: "Feature",
      geometry,
      properties: this.properties
    };
    if (this.id != null) {
      result.id = this.id;
    }
    return result;
  }
};
VectorTileFeature.types = ["Unknown", "Point", "LineString", "Polygon"];
function classifyRings(rings2) {
  const len = rings2.length;
  if (len <= 1) return [rings2];
  const polygons = [];
  let polygon, ccw;
  for (let i = 0; i < len; i++) {
    const area3 = signedArea(rings2[i]);
    if (area3 === 0) continue;
    if (ccw === void 0) ccw = area3 < 0;
    if (ccw === area3 < 0) {
      if (polygon) polygons.push(polygon);
      polygon = [rings2[i]];
    } else if (polygon) {
      polygon.push(rings2[i]);
    }
  }
  if (polygon) polygons.push(polygon);
  return polygons;
}
function signedArea(ring) {
  let sum = 0;
  for (let i = 0, len = ring.length, j = len - 1, p1, p2; i < len; j = i++) {
    p1 = ring[i];
    p2 = ring[j];
    sum += (p2.x - p1.x) * (p1.y + p2.y);
  }
  return sum;
}
var VectorTileLayer = class {
  /**
   * @param {PbfReader} pbf
   * @param {number} [end]
   */
  constructor(pbf, end) {
    this.version = 1;
    this.name = "";
    this.extent = 4096;
    this.length = 0;
    this._pbf = pbf;
    this._keys = [];
    this._values = [];
    this._features = [];
    if (end === void 0) end = pbf.length;
    while (pbf.pos < end) {
      const tag = pbf.readVarint();
      if (tag === 10) this.name = pbf.readString();
      else if (tag === 18) {
        this._features.push(pbf.pos);
        pbf.skip(tag);
      } else if (tag === 26) this._keys.push(pbf.readString());
      else if (tag === 34) this._values.push(readValueMessage(pbf));
      else if (tag === 40) this.extent = pbf.readVarint();
      else if (tag === 120) this.version = pbf.readVarint();
      else pbf.skip(tag);
    }
    this.length = this._features.length;
  }
  /** return feature `i` from this layer as a `VectorTileFeature`
   * @param {number} i
   */
  feature(i) {
    if (i < 0 || i >= this._features.length) throw new Error("feature index out of bounds");
    this._pbf.pos = this._features[i];
    const end = this._pbf.readVarint() + this._pbf.pos;
    return new VectorTileFeature(this._pbf, end, this.extent, this._keys, this._values);
  }
};
function readValueMessage(pbf) {
  let value = null;
  const end = pbf.readVarint() + pbf.pos;
  while (pbf.pos < end) {
    const tag = pbf.readVarint();
    value = tag === 10 ? pbf.readString() : tag === 21 ? pbf.readFloat() : tag === 25 ? pbf.readDouble() : tag === 32 ? pbf.readVarint(true) : tag === 40 ? pbf.readVarint() : tag === 48 ? pbf.readSVarint() : tag === 56 ? pbf.readBoolean() : (pbf.skip(tag), null);
  }
  if (value == null) {
    throw new Error("unknown feature value");
  }
  return value;
}
var VectorTile = class {
  /**
   * @param {PbfReader} pbf
   * @param {number} [end]
   */
  constructor(pbf, end = pbf.length) {
    const layers = /* @__PURE__ */ Object.create(null);
    while (pbf.pos < end) {
      const tag = pbf.readVarint();
      if (tag === 26) {
        const layer = new VectorTileLayer(pbf, pbf.readVarint() + pbf.pos);
        if (layer.length) layers[layer.name] = layer;
      } else pbf.skip(tag);
    }
    this.layers = layers;
  }
};

// node_modules/pbf/index.js
var SHIFT_LEFT_32 = (1 << 16) * (1 << 16);
var SHIFT_RIGHT_32 = 1 / SHIFT_LEFT_32;
var TEXT_DECODER_MIN_LENGTH = 12;
var TEXT_DECODER_MIN_LENGTH_NON_ASCII = 32;
var utf8TextDecoder = new TextDecoder();
var PBF_VARINT = 0;
var PBF_FIXED64 = 1;
var PBF_BYTES = 2;
var PBF_FIXED32 = 5;
var PbfReader = class {
  /**
   * @param {Uint8Array | ArrayBuffer} buf
   */
  constructor(buf) {
    this.buf = ArrayBuffer.isView(buf) ? buf : new Uint8Array(buf);
    this.dataView = new DataView(this.buf.buffer, this.buf.byteOffset, this.buf.byteLength);
    this.pos = 0;
    this.type = 0;
    this._valueStart = -1;
    this.length = this.buf.length;
  }
  /**
   * @template T
   * @param {(tag: number, result: T, pbf: PbfReader) => void} readField
   * @param {T} result
   * @param {number} [end]
   */
  readFields(readField, result, end = this.length) {
    let field;
    while (field = this.nextField(end)) {
      readField(field, result, this);
    }
    return result;
  }
  /**
   * @template T
   * @param {(tag: number, result: T, pbf: PbfReader) => void} readField
   * @param {T} result
   */
  readMessage(readField, result) {
    return this.readFields(readField, result, this.readVarint() + this.pos);
  }
  readFixed32() {
    const val = this.dataView.getUint32(this.pos, true);
    this.pos += 4;
    return val;
  }
  readSFixed32() {
    const val = this.dataView.getInt32(this.pos, true);
    this.pos += 4;
    return val;
  }
  // 64-bit int handling is based on github.com/dpw/node-buffer-more-ints (MIT-licensed)
  readFixed64() {
    const val = this.dataView.getUint32(this.pos, true) + this.dataView.getUint32(this.pos + 4, true) * SHIFT_LEFT_32;
    this.pos += 8;
    return val;
  }
  readSFixed64() {
    const val = this.dataView.getUint32(this.pos, true) + this.dataView.getInt32(this.pos + 4, true) * SHIFT_LEFT_32;
    this.pos += 8;
    return val;
  }
  readFloat() {
    const val = this.dataView.getFloat32(this.pos, true);
    this.pos += 4;
    return val;
  }
  readDouble() {
    const val = this.dataView.getFloat64(this.pos, true);
    this.pos += 8;
    return val;
  }
  /**
   * @param {boolean} [isSigned]
   */
  readVarint(isSigned) {
    const buf = this.buf;
    const b0 = buf[this.pos++];
    if (b0 < 128) return b0;
    let val = b0 & 127, b;
    b = buf[this.pos++];
    val |= (b & 127) << 7;
    if (b < 128) return val;
    b = buf[this.pos++];
    val |= (b & 127) << 14;
    if (b < 128) return val;
    b = buf[this.pos++];
    val |= (b & 127) << 21;
    if (b < 128) return val;
    b = buf[this.pos];
    val |= (b & 15) << 28;
    return readVarintRemainder(val, isSigned, this);
  }
  readSVarint() {
    const num = this.readVarint();
    if (num < 4294967296) return num >>> 1 ^ -(num & 1);
    return num % 2 === 1 ? (num + 1) / -2 : num / 2;
  }
  readBoolean() {
    return Boolean(this.readVarint());
  }
  readString() {
    const end = this.readVarint() + this.pos;
    const pos = this.pos;
    this.pos = end;
    const len = end - pos;
    if (len >= (this.buf[pos] < 128 ? TEXT_DECODER_MIN_LENGTH : TEXT_DECODER_MIN_LENGTH_NON_ASCII)) {
      return utf8TextDecoder.decode(this.buf.subarray(pos, end));
    }
    return readUtf8(this.buf, pos, end);
  }
  readBytes() {
    const end = this.readVarint() + this.pos, buffer = this.buf.subarray(this.pos, end);
    this.pos = end;
    return buffer;
  }
  // verbose for performance reasons; doesn't affect gzipped size
  /**
   * @param {number[]} [arr]
   * @param {boolean} [isSigned]
   */
  readPackedVarint(arr = [], isSigned) {
    const end = this.readPackedEnd();
    const buf = this.buf;
    let pos = this.pos;
    while (pos < end) {
      const b0 = buf[pos];
      if (b0 < 128) {
        arr.push(b0);
        pos++;
        continue;
      }
      const b1 = buf[pos + 1];
      if (b1 < 128) {
        arr.push(b0 & 127 | b1 << 7);
        pos += 2;
        continue;
      }
      this.pos = pos;
      arr.push(this.readVarint(isSigned));
      pos = this.pos;
    }
    this.pos = pos;
    return arr;
  }
  /** @param {number[]} [arr] */
  readPackedSVarint(arr = []) {
    const end = this.readPackedEnd();
    while (this.pos < end) arr.push(this.readSVarint());
    return arr;
  }
  /** @param {boolean[]} [arr] */
  readPackedBoolean(arr = []) {
    const end = this.readPackedEnd();
    while (this.pos < end) arr.push(this.readBoolean());
    return arr;
  }
  /** @param {number[]} [arr] */
  readPackedFloat(arr = []) {
    const end = this.readPackedEnd();
    while (this.pos < end) arr.push(this.readFloat());
    return arr;
  }
  /** @param {number[]} [arr] */
  readPackedDouble(arr = []) {
    const end = this.readPackedEnd();
    while (this.pos < end) arr.push(this.readDouble());
    return arr;
  }
  /** @param {number[]} [arr] */
  readPackedFixed32(arr = []) {
    const end = this.readPackedEnd();
    while (this.pos < end) arr.push(this.readFixed32());
    return arr;
  }
  /** @param {number[]} [arr] */
  readPackedSFixed32(arr = []) {
    const end = this.readPackedEnd();
    while (this.pos < end) arr.push(this.readSFixed32());
    return arr;
  }
  /** @param {number[]} [arr] */
  readPackedFixed64(arr = []) {
    const end = this.readPackedEnd();
    while (this.pos < end) arr.push(this.readFixed64());
    return arr;
  }
  /** @param {number[]} [arr] */
  readPackedSFixed64(arr = []) {
    const end = this.readPackedEnd();
    while (this.pos < end) arr.push(this.readSFixed64());
    return arr;
  }
  readPackedEnd() {
    return this.type === PBF_BYTES ? this.readVarint() + this.pos : this.pos + 1;
  }
  /**
   * Advance to the next field. Returns the field number, or 0 at end-of-message.
   * @param {number} [end]
   */
  nextField(end = this.length) {
    if (this.pos === this._valueStart) this.skip(this.type);
    if (this.pos >= end) return 0;
    const tag = this.readVarint();
    this.type = tag & 7;
    this._valueStart = this.pos;
    return tag >>> 3;
  }
  /** @param {number} val */
  skip(val) {
    const type = val & 7;
    if (type === PBF_VARINT) while (this.buf[this.pos++] > 127) {
    }
    else if (type === PBF_BYTES) this.pos = this.readVarint() + this.pos;
    else if (type === PBF_FIXED32) this.pos += 4;
    else if (type === PBF_FIXED64) this.pos += 8;
    else throw new Error(`Unimplemented type: ${type}`);
  }
};
function readVarintRemainder(l, s, p) {
  const buf = p.buf;
  let h, b;
  b = buf[p.pos++];
  h = (b & 112) >> 4;
  if (b < 128) return toNum(l, h, s);
  b = buf[p.pos++];
  h |= (b & 127) << 3;
  if (b < 128) return toNum(l, h, s);
  b = buf[p.pos++];
  h |= (b & 127) << 10;
  if (b < 128) return toNum(l, h, s);
  b = buf[p.pos++];
  h |= (b & 127) << 17;
  if (b < 128) return toNum(l, h, s);
  b = buf[p.pos++];
  h |= (b & 127) << 24;
  if (b < 128) return toNum(l, h, s);
  b = buf[p.pos++];
  h |= (b & 1) << 31;
  if (b < 128) return toNum(l, h, s);
  throw new Error("Expected varint not more than 10 bytes");
}
function toNum(low, high, isSigned) {
  return isSigned ? high * 4294967296 + (low >>> 0) : (high >>> 0) * 4294967296 + (low >>> 0);
}
function readUtf8(buf, pos, end) {
  let str = "";
  for (let i = pos; i < end; i++) {
    let c = buf[i];
    if (c > 127) {
      const b1 = buf[i + 1] ^ 128;
      const b2 = buf[i + 2] ^ 128;
      if (c >= 194 && c < 224 && b1 < 64 && i + 1 < end) {
        c = (c & 31) << 6 | b1;
        i++;
      } else if ((c & 240) === 224 && b1 < 64 && b2 < 64 && i + 2 < end && (c = (c & 15) << 12 | b1 << 6 | b2) >= 2048 && (c < 55296 || c > 57343)) {
        i += 2;
      } else {
        return utf8TextDecoder.decode(buf.subarray(pos, end));
      }
    }
    str += String.fromCharCode(c);
  }
  return str;
}

// src/near.ts
var KINDS = { hospital: "Krankenhaus", drinking_water: "Trinkwasser", spring: "Quelle", shelter: "Schutzh\xFCtte, Unterstand", pharmacy: "Apotheke", police: "Polizei", fire_station: "Feuerwehr", station: "Bahnhof" };

// src/poi.ts
function pois(buf, key) {
  const [z, x, y] = key.split("/").map(Number), l = new VectorTile(new PbfReader(new Uint8Array(buf))).layers.poi, out2 = [];
  if (!l) return out2;
  for (let i = 0; i < l.length; i++) {
    const f = l.feature(i), p = f.properties, k = p.subclass === "station" && p.class === "railway" ? "station" : p.subclass;
    if (!Object.hasOwn(KINDS, k)) continue;
    const g = f.toGeoJSON(x, y, z).geometry;
    if (g.type === "Point") out2.push({ k, n: String(p["name:de"] || p.name || "").slice(0, 50), lat: +g.coordinates[1].toFixed(5), lon: +g.coordinates[0].toFixed(5) });
  }
  return out2;
}

// src/slim.ts
var KEEP = {
  water: { k: [] },
  waterway: { k: [] },
  landcover: { k: ["class"], only: ["class", ["wood", "forest", "wetland"]] },
  landuse: { k: ["class"], only: ["class", ["residential", "commercial", "industrial", "retail"]] },
  transportation: { k: ["class", "subclass", "brunnel", "layer", "access", "foot", "bicycle", "surface"] },
  transportation_name: { k: ["name"] },
  water_name: { k: ["name"] },
  place: { k: ["class", "name"] },
  mountain_peak: { k: ["name", "ele"] },
  boundary: { k: ["admin_level"] }
};
function read2(b) {
  const o = [];
  let p = 0;
  const vi = () => {
    let r = 0, m = 1, c;
    do {
      c = b[p++];
      r += (c & 127) * m;
      m *= 128;
    } while (c > 127);
    return r;
  };
  while (p < b.length) {
    const t = vi(), w = t & 7, f = t >>> 3;
    if (w === 0) o.push([f, 0, vi()]);
    else if (w === 2) {
      const n = vi();
      o.push([f, 2, b.subarray(p, p += n)]);
    } else {
      const n = w === 1 ? 8 : 4;
      o.push([f, w, b.subarray(p, p += n)]);
    }
  }
  return o;
}
var ints2 = (b) => {
  const o = [];
  let r = 0, m = 1;
  for (const c of b) {
    r += (c & 127) * m;
    if (c > 127) m *= 128;
    else {
      o.push(r);
      r = 0;
      m = 1;
    }
  }
  return o;
};
var vari = (n, o) => {
  while (n > 127) {
    o.push(n % 128 | 128);
    n = Math.floor(n / 128);
  }
  o.push(n);
};
var join = (a) => {
  let n = 0;
  for (const x of a) n += x.length;
  const o = new Uint8Array(n);
  n = 0;
  for (const x of a) {
    o.set(x, n);
    n += x.length;
  }
  return o;
};
var put = (f, w, v) => {
  const h = [];
  vari(f * 8 + w, h);
  if (typeof v === "number") {
    vari(v, h);
    return Uint8Array.from(h);
  }
  if (w === 2) vari(v.length, h);
  return join([Uint8Array.from(h), v]);
};
var drop = (z) => z >= 13 ? ["landcover", "landuse", "boundary"] : z <= 8 ? ["landuse", "transportation_name", "mountain_peak", "water_name", "waterway"] : ["transportation_name"];
var COARSE2 = { transportation: ["motorway", "trunk", "primary"], place: ["city", "town"] };
function slim(buf, z = 14) {
  const no = drop(z);
  const D3 = new TextDecoder(), E3 = new TextEncoder(), out2 = [];
  for (const [f, , lb] of read2(new Uint8Array(buf))) {
    if (f !== 3) continue;
    const L = read2(lb), name = D3.decode(L.find((x) => x[0] === 1)[2]), K = Object.hasOwn(KEEP, name) ? KEEP[name] : null;
    if (!K || no.includes(name)) continue;
    const keys = L.filter((x) => x[0] === 3).map((x) => D3.decode(x[2])), vals = L.filter((x) => x[0] === 4).map((x) => x[2]), str = (i) => {
      if (vals[i] === void 0) return "";
      const v = read2(vals[i])[0];
      return v && v[0] === 1 ? D3.decode(v[2]) : "";
    };
    const nk = /* @__PURE__ */ new Map(), nv = /* @__PURE__ */ new Map(), feats = [];
    for (const [g, , fb] of L) {
      if (g !== 2) continue;
      const P = read2(fb), t = ints2(P.find((x) => x[0] === 2)?.[2] ?? new Uint8Array()), m = {};
      for (let i = 0; i < t.length; i += 2) m[keys[t[i]]] = t[i + 1];
      if (K.k.includes("name")) {
        m.name = m["name:de"] ?? m.name ?? (name === "transportation_name" ? m.ref : void 0);
        if (m.name === void 0) continue;
      }
      if (name === "transportation" && /^(driveway|parking_aisle|drive-through|drive_through)$/.test(str(m.service))) continue;
      if (K.only && !K.only[1].includes(str(m[K.only[0]]))) continue;
      if (z <= 8 && COARSE2[name] && !COARSE2[name].includes(str(m.class))) continue;
      const tg = [];
      for (const k of K.k) {
        const v = m[k];
        if (v === void 0) continue;
        const vk = vals[v].join();
        if (!nk.has(k)) nk.set(k, nk.size);
        if (!nv.has(vk)) nv.set(vk, [nv.size, vals[v]]);
        vari(nk.get(k), tg);
        vari(nv.get(vk)[0], tg);
      }
      const ps = [];
      if (tg.length) ps.push(put(2, 2, Uint8Array.from(tg)));
      for (const x of P) if (x[0] === 3 || x[0] === 4) ps.push(put(x[0], x[1], x[2]));
      feats.push(put(2, 2, join(ps)));
    }
    if (!feats.length) continue;
    const ex = L.find((x) => x[0] === 5);
    out2.push(put(3, 2, join([put(15, 0, 2), put(1, 2, E3.encode(name)), ...feats, ...[...nk.keys()].map((k) => put(3, 2, E3.encode(k))), ...[...nv.values()].map((v) => put(4, 2, v[1])), ...ex ? [put(5, 0, ex[2])] : []])));
  }
  const r = join(out2);
  return r.buffer;
}

// tools/karten/build.ts
var [, , src, out = "out", land = "de", part] = process.argv;
var NET = process.env.TILES ?? "https://tiles.openfreemap.org/planet";
var best = null;
var gz = (b) => {
  const u = new Uint8Array(b), z = new Uint8Array(gzipSync(u, { level: 9 }));
  if (best === false || u.length < 2e3) return z;
  const f = join2(tmpdir(), `n${process.pid}`);
  try {
    writeFileSync(f, u);
    const o = new Uint8Array(execFileSync("libdeflate-gzip", ["-12", "-c", f], { maxBuffer: 1e9 }));
    best = true;
    return o.length < z.length && Buffer.compare(gunzipSync(o), u) === 0 ? o : z;
  } catch (e) {
    if (best) throw e;
    best = false;
    console.log("libdeflate fehlt, packe mit zlib");
    return z;
  }
};
var ab = (b) => b.buffer.slice(b.byteOffset, b.byteOffset + b.byteLength);
var welt = JSON.parse(readFileSync(new URL("./welt.json", import.meta.url), "utf8"));
var EXTRA = { ch: ["li"], it: ["sm", "va"], es: ["ad"], fr: ["mc"], gb: ["im"] };
var de = land === "de";
var core = de ? LAND.flatMap((l) => l.rings) : welt[land]?.rings ?? [];
var rings = de ? core : [...core, ...(EXTRA[land] ?? []).flatMap((x) => welt[x]?.rings ?? [])];
var all = /* @__PURE__ */ new Map();
if (src !== "europa" && src !== "verzeichnis") for (const r of rings) for (const c of landCells(r)) all.set(c.k, c);
var inAny = (rs, la, lo) => rs.some((r) => toLand(r, la, lo) === 0);
var box4 = (rs) => {
  const p = rs.flat(), x = p.map((q) => q[0]), y = p.map((q) => q[1]);
  return [Math.min(...x), Math.min(...y), Math.max(...x), Math.max(...y)];
};
var [bw, bs, be, bn] = rings.length ? box4(rings) : [0, 0, 0, 0];
var others = Object.entries(welt).filter(([k]) => k !== land).flatMap(([, w]) => w.rings).filter((r) => {
  const [a, b, c, d] = box4([r]);
  return a < be + 0.3 && c > bw - 0.3 && b < bn + 0.3 && d > bs - 0.3;
});
var edge = (c) => {
  for (let i = 0; i < 9; i++) {
    const a = i * Math.PI / 4, d = i === 8 ? 0 : 6, la = c.lat + Math.sin(a) * d / 111.2, lo = c.lon + Math.cos(a) * d / (111.2 * Math.cos(c.lat * Math.PI / 180));
    if (de ? !inAny(rings, la, lo) : inAny(others, la, lo)) return true;
  }
  return false;
};
var over = () => {
  if (de) return overview();
  const o = [];
  for (let z = 0; z <= 8; z++) for (let x = X(bw - 0.15, z); x <= X(be + 0.15, z); x++) for (let y = Y(bn + 0.1, z); y <= Y(bs - 0.1, z); y++) o.push(`${z}/${x}/${y}`);
  return o;
};
var tpl = "";
var net = async (k) => {
  for (let n = 0; ; n++) try {
    tpl ||= (await (await fetch(NET, { signal: AbortSignal.timeout(3e4) })).json()).tiles[0];
    const [z, x, y] = k.split("/"), q = await fetch(tpl.replace("{z}", z).replace("{x}", x).replace("{y}", y), { signal: AbortSignal.timeout(3e4), headers: { "user-agent": "nomad-karten (github.com/exzessivemusik-dev/nomad-karten)" } });
    if (q.status === 404) return new ArrayBuffer(0);
    if (!q.ok) throw new Error(`${k}: ${q.status}`);
    return q.arrayBuffer();
  } catch (e) {
    if (n >= 5) throw e;
    await new Promise((o) => setTimeout(o, 1500 * 2 ** n));
  }
};
var many = async (l, n, f) => {
  const o = [];
  let i = 0;
  await Promise.all(Array.from({ length: n }, async () => {
    while (i < l.length) {
      const j = i++;
      o[j] = await f(l[j]);
    }
  }));
  return o;
};
var lowTile = async (k) => {
  const b = slim(await net(k), parseInt(k));
  return [k, encode5([{ b, q: 1024, tol: TOL.low }])];
};
if (src === "verzeichnis") {
  const size = (d) => existsSync(d) ? readdirSync(d, { withFileTypes: true }).reduce((n, f) => n + (f.isDirectory() ? size(`${d}/${f.name}`) : statSync(`${d}/${f.name}`).size), 0) : 0, order2 = land === "de" ? [] : land.split(","), limit = Number(process.env.GRENZE ?? 96e7);
  if (process.env.HAUPT && !existsSync(`${out}/v1/index.json`)) throw new Error("Deutschland fehlt");
  const eu = existsSync(`${out}/v2/eu/teile.json`) ? JSON.parse(readFileSync(`${out}/v2/eu/teile.json`, "utf8")) : null;
  let sum = size(`${out}/v1`) + size(`${out}/v2/eu`);
  const lands = [];
  for (const d of readdirSync(`${out}/v2`).filter((d2) => existsSync(`${out}/v2/${d2}/entry.json`)).sort((a, b) => (order2.indexOf(a) + 99) % 99 - (order2.indexOf(b) + 99) % 99)) {
    const n = size(`${out}/v2/${d}`), e = JSON.parse(readFileSync(`${out}/v2/${d}/entry.json`, "utf8"));
    if (sum + n > limit) {
      console.log(`PASST NICHT: ${e.name}, ${n / 1e6} MB`);
      rmSync(`${out}/v2/${d}`, { recursive: true });
      continue;
    }
    sum += n;
    lands.push(e);
    console.log(`${e.name}: ${e.mb} MB Felder, ${e.low} MB \xDCbersicht, ${e.cells} Felder`);
  }
  writeFileSync(`${out}/v2/catalog.json`, JSON.stringify({ v: 2, eu, lands: lands.sort((a, b) => a.name.localeCompare(b.name, "de")) }));
  console.log("Seite gesamt:", sum / 1e6, "MB");
  if (!lands.length) throw new Error("Keine L\xE4nder");
} else if (src === "europa") {
  mkdirSync(out, { recursive: true });
  const ks = [], lim = Number(process.env.EUZ ?? 8), W = Object.entries(welt).map(([, w]) => w.rings).flat().map((r) => ({ r, b: box4([r]) }));
  for (let z = 0; z <= lim; z++) for (let x = X(-25, z); x <= X(42, z); x++) for (let y = Y(71.4, z); y <= Y(34.2, z); y++) {
    const w = lonOf(x, z), e = lonOf(x + 1, z), n2 = latOf(y, z), s = latOf(y + 1, z);
    if (z < 5 || W.some(({ r, b }) => b[0] < e && b[2] > w && b[1] < n2 && b[3] > s && (r.some(([a, c]) => a >= w && a <= e && c >= s && c <= n2) || toLand(r, (n2 + s) / 2, (w + e) / 2) === 0 || toLand(r, n2, w) === 0 || toLand(r, s, e) === 0))) ks.push(`${z}/${x}/${y}`);
  }
  console.log(ks.length, "Kacheln");
  const t = await many(ks, 8, lowTile), parts = [];
  let cur = [], n = 0;
  const flush = () => {
    if (!cur.length) return;
    const b = box(cur);
    writeFileSync(`${out}/${parts.length}.bin`, b);
    parts.push(b.length);
    cur = [];
    n = 0;
  };
  for (const x of t) {
    cur.push(x);
    n += x[1].length;
    if (n > 25e5) flush();
  }
  flush();
  for (let z = 0; z <= lim; z++) {
    const q = t.filter((x) => parseInt(x[0]) === z);
    console.log("Stufe", z, q.length, Math.round(q.reduce((s, x) => s + x[1].length, 0) / 1024), "KB");
  }
  writeFileSync(`${out}/teile.json`, JSON.stringify({ date: (/* @__PURE__ */ new Date()).toISOString().slice(0, 10), b: Date.now().toString(36), n: ks.length, parts }));
} else if (part) {
  const [i, n] = part.split("/").map(Number), db = new DatabaseSync(src, { readOnly: true }), get = db.prepare("select tile_data as d from tiles where zoom_level=? and tile_column=? and tile_row=?");
  const local = (k) => {
    const [z, x, y] = k.split("/").map(Number), r = get.get(z, x, 2 ** z - 1 - y);
    if (!r) return new ArrayBuffer(0);
    const b = new Uint8Array(r.d);
    return ab(b[0] === 31 && b[1] === 139 ? new Uint8Array(gunzipSync(b)) : b);
  };
  const by = /* @__PURE__ */ new Map();
  for (const c of all.values()) {
    const p = packOf(c.k).p;
    by.get(p)?.push(c) ?? by.set(p, [c]);
  }
  const mine = [...by].sort((a, b) => a[0] < b[0] ? -1 : 1).filter((_, j) => j % n === i), res = {};
  let edges = 0, empty = 0;
  for (const [p, cs] of mine) {
    const [px, py] = p.split("_").map(Number), keys = [9, 10, 11].flatMap((z) => {
      const f = 2 ** (z - 9), o = [];
      for (let x = 0; x < f; x++) for (let y = 0; y < f; y++) o.push(`${z}/${px * f + x}/${py * f + y}`);
      return o;
    }), low = box(await many(keys, 4, lowTile)), spots = [], data = Array(64).fill(new Uint8Array());
    for (const c of cs) {
      const t = netOf(c), e = edge(c), raw = e ? await many(t, 6, net) : t.map(local);
      if (e) edges++;
      raw.forEach((b2, j) => {
        if (j && b2.byteLength) for (const s of pois(b2, t[j])) spots.push([s.k, s.n, s.lat, s.lon]);
      });
      if (!raw.some((b2) => b2.byteLength)) empty++;
      const b = encode5(raw.map((r, j) => ({ b: slim(r, j ? 14 : 12), q: 1024, tol: j ? TOL.fine : TOL.mid }))), d = openMap(ab(b));
      for (let j = 0; j < 17; j++) if (!d[j]) throw new Error(`Feld ${c.k} nicht lesbar`);
      data[packOf(c.k).i - 2] = b;
    }
    const sp = spots.length ? gz(new TextEncoder().encode(JSON.stringify(spots))) : new Uint8Array(), parts = [low, sp, ...data];
    res[p] = parts.map((x) => x.length);
    writeFileSync(`${out}/${p}.bin`, Buffer.concat(parts));
    console.log(p, cs.length, "Felder", Math.round(parts.reduce((s, x) => s + x.length, 0) / 1024), "KB");
  }
  process.send({ res, edges, empty });
  process.disconnect();
} else {
  mkdirSync(out, { recursive: true });
  const n = Math.min(4, availableParallelism()), t0 = Date.now();
  console.log(`${all.size} Felder, ${n} Prozesse`);
  const rs = await Promise.all(Array.from({ length: n }, (_, i) => new Promise((ok, no) => {
    let r;
    const c = fork(process.argv[1], [src, out, land, `${i}/${n}`]);
    c.on("message", (m) => {
      r = m;
    });
    c.on("exit", (code) => code || !r ? no(new Error(`Teil ${i} abgebrochen`)) : ok(r));
  })));
  const base = box(await many(over(), 4, lowTile));
  writeFileSync(`${out}/base.bin`, base);
  const packs = Object.assign({}, ...rs.map((r) => r.res)), ix = { v: 2, date: (/* @__PURE__ */ new Date()).toISOString().slice(0, 10), b: Date.now().toString(36), base: base.length, packs, ...de ? {} : { rings } };
  writeFileSync(`${out}/index.json`, JSON.stringify(ix));
  const mb = (f) => Math.round(Object.values(packs).reduce((s, l) => s + f(l), 0) / 1e5) / 10, sum = { pakete: Object.keys(packs).length, uebersichtMB: Math.round((mb((l) => l[0]) + base.length / 1e6) * 10) / 10, felderMB: mb((l) => l.slice(2).reduce((s, x) => s + x, 0)), randfelder: rs.reduce((s, r) => s + r.edges, 0), leer: rs.reduce((s, r) => s + r.empty, 0), minuten: Math.round((Date.now() - t0) / 6e3) / 10 };
  console.log(sum);
  if (!de) writeFileSync(`${out}/entry.json`, JSON.stringify({ id: land, name: welt[land].name + (land === "ch" ? " und Liechtenstein" : ""), date: ix.date, mb: sum.felderMB, low: sum.uebersichtMB, cells: all.size, box: [bw, bs, be, bn] }));
  if (!process.env.PROBE && sum.leer > all.size * 0.05) throw new Error("Zu viele leere Felder");
  if (sum.uebersichtMB + sum.felderMB > 950) throw new Error("Zu gro\xDF f\xFCr GitHub Pages");
}
