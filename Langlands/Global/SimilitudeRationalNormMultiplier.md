# Norm and multiplier with the multiplier restricted to the base

Let \(k\subset F\subset E\) be fields, where \(E/F\) is separable quadratic,
and let \(B\) be central simple over \(E\). Let \(\sigma\) be an \(F\)-linear
involution inducing the nontrivial automorphism of \(E/F\). For any commutative
\(k\)-algebra \(R\), write \(S=F\otimes_k R\).

The map `restrictScalarsSimilitudeMap` uses the tensor identification
\(R\otimes_k B\simeq S\otimes_F B\). It sends \((g,c)\) with \(c\in R^\times\)
and \(g\sigma_R(g)=c\) to the corresponding \(S\)-point with multiplier
\(1\otimes c\). The pure-tensor formula for the identification proves that it
intertwines the two extended involutions.

The group `restrictedNormMultiplierTarget` is the pullback of the
norm-multiplier target on \(S\)-points along the multiplier inclusion
\(R^\times\to S^\times\). Its pairs consist of \(x\in(E\otimes_F S)^\times\)
and \(c\in R^\times\), with \(x\bar x\) equal to the \(n\)-th power of the
scalar image of \(c\). Here \(n\) is the reduced degree of \(B\).
The map `restrictedNormMultiplierMap` sends a similitude to its relative
reduced norm and its original multiplier. Its kernel is isomorphic to the
special unitary group on \(S\)-points by
`specialUnitaryEquivRestrictedNormMultiplierKernel`. The proof uses
injectivity of the scalar inclusion to identify the two kernel conditions.
Every special unitary point over \(S\) comes from a point with multiplier
one over \(R\), by the inverse tensor identification.

For \(k=\mathbb Q\) and a second-kind involution on a finite-dimensional
simple rational algebra, `rationalNormMultiplierMap` uses the center
\(E\) of \(B\) and its fixed field \(F\).
`rationalTwistNormMultiplierMap` uses the same target for the hermitian
twist. The multiplier coordinate of both maps is a unit of \(R\).
