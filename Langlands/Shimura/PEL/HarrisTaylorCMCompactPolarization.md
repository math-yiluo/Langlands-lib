# Exact polarizations on compact Tate-normalized Harris CM representatives

The numerical condition gives relative dimension `[E : ℚ] n²`, which is
positive. `CompactTateCMRepresentative.primitivePolarization` applies the
primitive factor construction for positive-dimensional abelian schemes to the
representative's existing polarization and chosen dual. Doubling the factor
gives an actual polarization on that abelian scheme. Rationally it is `2/k`
times the original polarization, where `k` is the positive integer multiple
exhibited by the primitive factor.

For an integral overlap witness, `integralPolarizationMultiple` identifies the
rationalization of the actual dual pullback with the existing rational dual
pullback and then clears denominators. On a common connected test, the
primitive factors of the original representatives pull back to primitive
factors with the same positive integer multiple equations. The integral
cross-multiple equation therefore identifies the doubled primitive factors
exactly under the overlap isomorphism and the changed dual presentations.
