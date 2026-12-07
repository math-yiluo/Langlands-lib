# The scalar in the inverse relation

The inverse relation in Mœglin–Waldspurger, §I.1 (1), specializes the
cocycle to an involutive permutation. The defining normalization
`N(σ, π, s) = r(σ, π, s)⁻¹ M(σ, π, s)` gives this relation when the
opposite unnormalized operators compose to the product of their two
normalizing factors times the identity.

`normalizedInverse_of_unnormalizedScalar` implements this implication
with denominators cleared. The parameters where the two normalizing
numerators and the two unnormalized denominators are nonzero form a
dense open set after reindexing the second set of parameters. The proof
composes the two normalization equations and uses the scalar hypothesis
on the intersection with its open set. Cancelling the nonzero factors
there gives the normalized composition. The identity-permutation
numerator formula yields the cleared inverse relation, which
`cocycle_of_eqOn_open` extends to every parameter.

For an adjacent transposition, `adjacent_scalar_of_gammaProduct` applies
the crossed gamma factor identity to the composition of the two regular
unnormalized values. Replacing the numerators by the values times their
denominators yields the cleared composition scalar.

`AdjacentGammaCompositionStatement` expresses the opposite intertwining
scalar using the two certified Rankin–Selberg gamma factors and the
self-dual intertwining measure. The signed permutation representatives
are those of `IsSelfDualUnnormalizedPresentation`.
`normalizedAdjacentInverse_of_gammaComposition` extracts the forward
and reverse pair factors from the normalized presentations. The
reflected L-polynomial of each pair is the L-polynomial of the other
pair, so the two nonzero normalizing numerators permit both gamma
evaluations. The two scalar lemmas then prove
`NormalizedAdjacentInverseStatement` from the gamma composition identity.
