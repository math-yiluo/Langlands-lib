# Separating normalized frequencies from conjugate lattices

`Langlands.Endoscopy.Tempered.ConicSeparationStatement` isolates a geometric
step toward `ConicVanishing` in `ShellDescentStatement`. This is an auxiliary
result for the character expansion used in AGIKMS, *Local intertwining
relations and co-tempered A-packets of classical groups*, Appendix D.4,
pp. 188–189. It comes from uniform separation of two compact families and
`Langlands.HarmonicAnalysis.projectedAnnihilator`.

Let \(Y\) be a finite-dimensional vector space over a nonarchimedean local
field \(F\), with the module topology, Borel structure and additive Haar
measure. Use a symmetric nondegenerate bilinear form \(\beta\) and a
nontrivial unitary additive character \(\psi\) to write
\[
 e(z,x)=\psi(\beta(z,x)),\qquad
 M^\perp=\{z\mid e(y,z)=1\text{ for all }y\in M\}.
\]
A group \(G\) acts by continuous \(F\)-linear transformations preserving
\(\beta\). Let \(\chi\) be a continuous \(G\)-invariant map from \(Y\) to a
Hausdorff space. Fix \(p\in F^\times\) with \(p^h\to0\).

For each compact \(C\) disjoint from \(\chi^{-1}\{\chi(0)\}\) and compact
open additive subgroups \(M,W\) of \(Y\), there are a compact \(K\subset Y\)
and a neighborhood \(V\) of zero in \(F\) with the following property.
Whenever \(h\ge0\) and \(p^h(x+M)\subset C\), some integer \(m\ge0\)
satisfies \(p^m x\in K\) and \(p^m M^\perp\subset M^\perp\), and for
**every** \(s\in V\) and \(g\in G\) there exists \(z\in M^\perp\) with
\[
 g^{-1}(s z)\in W,\qquad e(z,p^m x)\ne1 .
\]
Thus one can choose the dilation before the translating direction. The
compactness of the normalized centers lets one control their pairings
with small chart errors uniformly.
