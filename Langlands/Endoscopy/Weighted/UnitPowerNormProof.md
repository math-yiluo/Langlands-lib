# Norms of differences of unit powers near one

`Langlands.Endoscopy.Weighted.LogGerm.unitPowerNorm` proves
[`UnitPowerNormStatement`](LogGerm.md). Let $F$ be a characteristic-zero
nonarchimedean local field with its residue-normalized absolute value.
For each positive integer $m$ with $|m|_F=1$, there is a neighborhood of
$1$ in $F^\times$ on which both identities hold
\[
 |x^m-x^{-m}|_F=|x-x^{-1}|_F,\qquad |x^m-1|_F=|x-1|_F.
\]

The symmetric identity is the scalar comparison used for logarithmic
factors in C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1 (2016), II.4.7, proof of (5), printed p. 308
(`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).
There the exponents are prime to the residue characteristic. The ordinary
identity applies the same calculation to the distance from a root value
to one in `LogGerm.domain`.

## Proof

By `Langlands.LocalField.residueNormalizedMetric`, the given topology
comes from an ultrametric with $d(z,0)=|z|_F$. The sphere of radius one
about zero is open by `IsUltrametricDist.isOpen_sphere`. Thus it is a
neighborhood of the image of $m$ in $F$.

Suppose $a$ and $b$ tend to one along the same filter. Each summand of
\[
 S_m(a,b)=\sum_{i=0}^{m-1}a^i b^{m-1-i}
\]
tends to one, so the sum tends to $m$ and eventually has absolute value
one. Mathlib's `geom_sum₂_mul` gives
\[
 a^m-b^m=S_m(a,b)(a-b).
\]
Multiplicativity now gives $|a^m-b^m|_F=|a-b|_F$ eventually. The
factorization also works at $a=b$ since it uses no division.

As $x$ tends to one in $F^\times$, its image in $F$ tends to one by
continuity of the inclusion. Its inverse also tends to one by continuity
of inversion at the nonzero point $1$. Apply the calculation to
$(a,b)=(x,x^{-1})$ and $(x,1)$, then intersect the two neighborhoods.
