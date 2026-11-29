# Automorphy of normalized Levi slices

`SquareIntegrableLeviSliceAutomorphyStatement` concerns a standard parabolic
\(P=MU\) in a compatible family over a number field. The compact \(K\) is
maximal, gives Iwasawa decomposition for the minimal parabolic, and pulls
back to a maximal compact in each standard Levi. For a square-integrable
inducing form \(\phi\) and every \(k\in K\), the slice
\(m\mapsto \delta_P(m)^{-1/2}\phi(mk)\) is automorphic on the rational
Levi quotient. Its compact is the pullback of \(K\cap G(F_\infty)\) and
its matrix embedding is the restriction of the ambient embedding.

## Proof

First restrict an automorphic inducing function to \(m\mapsto\phi(mk)\).
Rational invariance follows by mapping rational Levi points into the
inducing subgroup. Smoothness of the infinite slices follows by
postcomposition with the Levi point map and right translation by the
infinite component of \(k\). At the finite places, pull back the
conjugate of an open level by the finite component of \(k\).

Every translate of the restriction by the Levi compact is the restriction
of an ambient compact translate. The full compact orbit spans a
finite-dimensional space by `finiteDimensional_compactRightTranslateSpan_of_adelicSmooth`.
For the differential operators, `parabolicLeviCenterRestriction` gives the
finite homomorphism between enveloping centres for the chosen infinite
translate. `exists_cofinite_center_ideal_of_leviRestriction` supplies a
single finite-codimension annihilator for the restricted infinite slices.
Moderate growth follows from the ambient bound after right translation
by \(k\). The ambient matrix height at a Levi point is the height for the
restricted matrix representation.

For the normalized restriction, twist the original inducing function by
the Iwasawa height with parameter \(-\rho_P\), where
\(\rho_P\) is the half-modulus parameter. `parameterTwistAutomorphyReduction`
and `parameterTwistCenterFiniteReduction` preserve automorphy of this
twist. Since the Iwasawa height is zero on \(K\), at \(mk\) the twisting
factor equals \(\delta_P(m)^{-1/2}\). Apply the translated Levi restriction
to this twisted function.

## Provenance

Mœglin–Waldspurger, *Spectral Decomposition and Eisenstein Series*,
I.2.17, printed pp. 37–38, gives the Levi slice criterion and the
restriction of enveloping-centre operators. Bernstein–Lapid,
*On the meromorphic continuation of Eisenstein series*, §2.2, p. 191,
uses the automorphy of the Iwasawa parameter twist on the same inducing
quotient. Lapid, *On Arthur's asymptotic inner product formula of truncated
Eisenstein series*, §2, printed p. 311, supplies the square-integrable
inducing space and the normalization by \(\rho_P\).
