# Chow's theorem for compact complex submanifolds of projective space

`projectiveSubmanifoldAlgebraicity` proves
`ProjectiveSubmanifoldAlgebraicityStatement` in
`Langlands.AlgebraicGeometry.PointManifold`. This is the existence assertion
for an embedded projective complex manifold in J. S. Milne,
*Introduction to Shimura Varieties*, Theorem 3.11 (printed p. 291).

The proof applies `projectiveSubmanifoldAlgebraicity_of_premises` from
`ProjectiveSubmanifoldReduction`. For an injective holomorphic immersion
`φ : M → ℙ^N(ℂ)` of a compact complex manifold, the reduction obtains a
Zariski-closed subset with complex points `Set.range φ` from
`compactImmersionZariskiClosed`. It takes the reduced induced closed subscheme
`X` on that subset. The theorem `reducedSubmanifoldSmooth` gives smoothness of
`X` over `ℂ` in the dimension of `M`. The reduction identifies `X(ℂ)` with the
image of `φ` via the closed immersion `i` and uses
`closedImmersionSubmanifoldDiffeomorph` to obtain the analytic diffeomorphism
`ψ : M ≃ X(ℂ)` satisfying `ψ x ≫ i = φ x`. The structure morphism of `X` is
proper because it is the composite of the closed immersion and the proper
structure morphism of projective space.
