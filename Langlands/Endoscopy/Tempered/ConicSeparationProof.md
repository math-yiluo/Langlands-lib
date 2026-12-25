# Proof of conic separation

`Langlands.Endoscopy.Tempered.conicSeparation` proves
`ConicSeparationStatement`. We use the notation of the statement and write
\(e(z,x)=\psi(\beta(z,x))\), \(L=M^\perp\) and \(D=W^\perp\). Since \(Y\) is
finite-dimensional over \(F\), it is locally compact, second countable and
exhausted by compact open subgroups, so the duality results for the
self-dual bicharacter \(e\) apply. They show that \(L\) is compact open and
that \(D\) is compact.

**Uniform separation.** The set of \((t,u,c,y,w)\in F\times F\times Y^3\)
with \(\chi(c-ty)\ne\chi(uw)\) is open, because \(\chi\) is continuous and
its target is Hausdorff. It contains \(\{(0,0)\}\times C\times M\times D\),
because there the inequality reads \(\chi(c)\ne\chi(0)\), which is the
disjointness hypothesis. The generalized tube lemma, applied to the compact
set \(C\times M\times D\), gives a neighborhood \(U\) of \((0,0)\) in
\(F\times F\) such that
\[
 \chi(c-ty)\ne\chi(uw)
 \quad((t,u)\in U,\ c\in C,\ y\in M,\ w\in D).
\]
The private lemma `ConicSeparation.separate` proves this.

**Stability of \(L\).** The tube lemma applied to \(\{0\}\times L\) and the
open preimage of \(L\) under scalar multiplication gives a neighborhood of
\(0\) in \(F\) which maps \(L\) into \(L\). Since \(p^m\to0\), there is
\(J\) such that \(p^mL\subset L\) for all \(m\ge J\)
(`ConicSeparation.stable`).

**Normalization.** Choose an open set \(A\subset U\) containing \((0,0)\)
and \(H\) with \((p^H,0)\in A\). Put \(I=\{0,\dots,H+J\}\),
\(K=\bigcup_{k\in I}p^{-k}C\), which is compact, and let \(V\) be the set
of \(s\in F\) such that \((0,p^ks)\in U\) and \((p^H,p^ks)\in U\) for every
\(k\in I\). It is a neighborhood of \(0\) as a finite intersection of
neighborhoods, by continuity of \(s\mapsto(0,p^ks)\) and
\(s\mapsto(p^H,p^ks)\).

Let \(p^h(x+M)\subset C\); in particular \(p^hx\in C\). Write \(h=k+m\)
with \(k\in I\) as follows.

- If \(h\le H+J\), take \(k=h\) and \(m=0\). For \(y\in M\) the point
  \(c=p^h(x-y)\) lies in \(C\), and the separation with \((t,u)=(0,p^ks)\)
  gives \(\chi(p^h(x-y))\ne\chi(p^ksw)\).
- Otherwise take \(k=H\) and \(m=h-H\ge J\). With \(c=p^hx\) and
  \((t,u)=(p^H,p^ks)\) the separation gives
  \(\chi(p^hx-p^Hy)\ne\chi(p^ksw)\).

In both cases \(p^mL\subset L\), the center \(p^mx=p^{-k}(p^hx)\) lies in
\(K\), and
\[
 \chi\bigl(p^k(p^mx-y)\bigr)\ne\chi(p^ksw)
 \quad(s\in V,\ y\in M,\ w\in D).
\]
The private lemma `ConicSeparation.normalize` proves this step.

**The phase.** Fix \(s\in V\) and \(g\in G\). The additive maps
\(i(z)=g^{-1}(sz)\) and \(a(w)=g(sw)\) satisfy \(e(a(w),z)=e(w,i(z))\),
by the \(G\)-invariance of \(\beta\), the commutation of the actions of
\(G\) and \(F\), and bilinearity; \(a\) is continuous. Suppose that
\(e(z,p^mx)=1\) for every \(z\in L\) with \(i(z)\in W\). Then
\(p^mx\) annihilates \(i^{-1}(W)\cap L\), and
`Langlands.HarmonicAnalysis.projectedAnnihilator` together with
`compactOpenDoubleAnnihilator` (which gives \(L^\perp=M\)) yields
\[
 p^mx\in\bigl(i^{-1}(W)\cap L\bigr)^\perp=a(D)+M .
\]
Write \(p^mx=a(w)+y\) with \(w\in D\) and \(y\in M\). Then
\(p^k(p^mx-y)=p^k\,g(sw)=g(p^ksw)\), so the \(G\)-invariance of \(\chi\)
gives \(\chi(p^k(p^mx-y))=\chi(p^ksw)\), contradicting the inequality
above. Hence some \(z\in L\) has \(g^{-1}(sz)\in W\) and
\(e(z,p^mx)\ne1\).
