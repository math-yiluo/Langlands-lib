# Reduction of the automorphic split-place bound to the local split-algebra bound

`Langlands.Automorphic.DivisionHeckeClass.DivisionMemberGammaSplitLevelReductionStatement`
asserts that `SplitSimpleAlgebraGammaLevelStatement` implies
`DivisionMemberGammaSplitLevelStatement`.

At a finite split place `w`, the completion is a p-adic field and the split algebra is
`B = E_w ⊗[E] A`. The finite-place occurrence theorem `exists_finite_factor` supplies a
nonzero intertwining linear map from an irreducible admissible representation into the
closed irreducible automorphic summand `T`. An image vector that is nonzero has a nonzero
self-coefficient at the identity. Smoothness of the vector and invariance of the inner
product give a bi-smooth coefficient on `Bˣ` through the unit chart. The automorphic gamma
factor for the member coefficients satisfies the same functional equation on the singleton
containing this coefficient. This gives the local lower bound for each member gamma factor.
Under the upper-bound hypothesis, pull back the common open subgroup along the unit chart.
The intertwiner sends a nonzero local fixed vector to a nonzero fixed vector in `T`, since
its source is irreducible and the intertwiner is injective.

This implication is derived from the finite-place occurrence in
`Langlands.TraceFormula.L2Factorization.FiniteClauses` and the coefficient and gamma
definitions in `Langlands.Automorphic.DivisionMemberGammaFactor`.
