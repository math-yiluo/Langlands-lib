# Changing the diagonalizer in the splitting cocycle

`Langlands.Endoscopy.Real.realEllipticKostant` proves
[`RealEllipticKostantStatement`](RealEllipticKostantStatement.md). The point of the
formula is that one torus element accounts for the change of diagonalizer for
**all** choices of a-data. The coordinates and existence of a normalized
$g$ carrying $H_0$ to $Z$ are hypotheses.

Write $C(b)=\mathrm{correction}(l,b)$ and $N=\mathrm{representative}(\varphi,n)$
for the product of the coroot contributions and the final representative.
Put $m=kg$. Since $S(k)=k$, `EllipticKostant.cocycle` gives
\[
  m^{-1}S(m)=g^{-1}S(g)=\iota(C(ca))N.
\]
Both $m$ and $h$ carry $H_0$ to $k\cdot Z$. Thus $m^{-1}h$ fixes $H_0$,
and `Rational.regular` supplies a point $d$ with $\iota(d)=m^{-1}h$.
This only uses membership in the image of $\iota$.

The conjugation hypothesis for $h$ is needed only at $d^{-1}$. Indeed,
$h\iota(d^{-1})h^{-1}=mh^{-1}$. Applying $S$ and multiplying on the right by
$h$ gives
\[
  S(m)S(h)^{-1}h=h\iota(\sigma(d)^{-1}).
\]
Substitution in `EllipticSplitting.transported` now gives the boundary in the
specified direction,
\[
  \iota(C(ca))N S(h)^{-1}h
  =m^{-1}h\iota(\sigma(d)^{-1})
  =\iota(d/\sigma(d))=\iota(\delta d).
\]
Finally $C$ is a homomorphism, so $C(b)=C(b/(ca))C(ca)$.
`EllipticSplitting.transported_mul` pulls the first factor out on the left,
yielding $\iota(C(b/(ca))\,\delta d)$ with the same $d$.

The change by right multiplication in the torus and the convention for the
negative Kostant section occur in Kottwitz, *Transfer factors for Lie algebras*
(1999), p. 135, the paragraph before Lemma 4.3 and the lemma itself
(`kottwitz-transfer-lie-1999-pdf`, SHA-256
`061b0afa0463613f86b5320cf657f635c466126df2c2d88daa15408f16f862f7`).
