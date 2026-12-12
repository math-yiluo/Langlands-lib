# Reduction of the order-zero trace formula to the character estimate

`Langlands.RealReductive.TemperedCharacterTraceOrderZeroReductionStatement` is an
internal implication between two statements on the same real reductive group with
the same Borel structure on its zero group and the same Hilbert space universe.
The premise gives integrability of the regular character times
\(\Xi(1+\sigma)^{-r}\) for some nonnegative \(r\). The conclusion gives absolute
convergence and the finite orthonormal trace formula of
`TemperedCharacterTraceOrderZeroStatement` for continuous bi-\(K\)-finite functions
with all order-zero seminorms finite.

This separates the character estimate from the approximation argument in the
paired page of `TemperedCharacterTraceOrderZeroStatement`. The model is the
passage to integrals of compact components in Harish-Chandra, *Discrete series
for semisimple Lie groups II* (1966), pp. 51–53, Theorems 9 and 10 and the
corollary of Theorem 9. The implication uses the Library's continuous tests and
zero group. It is an internal formulation. The other analytic inputs to the
suggested argument are the Library theorems `temperedLpXi` and
`xiSquareWeightIntegrable`.
