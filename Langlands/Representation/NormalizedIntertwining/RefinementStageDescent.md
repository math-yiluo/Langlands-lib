# Holomorphy from embeddings of the blocks into inner inductions

This module gives the form of the descent of Mœglin and Waldspurger, *Le spectre résiduel
de GL(n)*, Ann. Sci. ÉNS 22 (1989), §I.6.3, printed p. 623, in which each block of `π` is
embedded into an induced representation of finer blocks.

Refine every block `i` of a shape `B` into the consecutive blocks of a shape `S i`, and let
`ξ` be blocks of the flattened shape `B.flatten S` with a parameter `v`. Let
`f i : π i → Ind(ξ_{(i, ·)}, v_{(i, ·)})` be injective intertwining maps into the inner
normalized inductions. Inducing in stages embeds `I(π, t)` into `I(ξ, u t)`, where
`u(t)_{(i, j)} = t_i + v_{(i, j)}`, and `τ = refinedPermutation B S σ` is the refined
permutation of `σ`.

`flatten_size_symm` records that the flattened block of a nested label `(i, j)` has the size
of the inner block `j` of `S i`, and `flattenOuter` sends a flattened block to the outer block
containing it.

`normalizedHolomorphicAt_of_fixedRefinementStageMaps` assumes that for every `b` the map `u`
sends a convergence chamber of `σ` into the convergence chamber of `τ` of parameter `b`, and
that for all choices of the pair factors the normalizing factors of `(σ, π, t)` and
`(τ, ξ, u t)` agree, with nonzero numerator, on a convergence chamber of `σ`. If
`N(τ, ξ, ·)` is holomorphic at `u s`, then `N(σ, π, ·)` is holomorphic at `s`.

Proof. The block permutations of `σ⁻¹` on `B` and of `τ⁻¹` on the flattened shape agree.
`orderedRefinementInducedIntegralSquare` gives, from the maps `f i`, the injective
induced-in-stages maps on both sides, their fixed compact-chart maps, and the commutation
of the standard integrals with them on the convergence chambers. Inversion pair factors
(`inversionPairFactorsExistence`) and an unnormalized presentation
(`unnormalizedPresentationExistence_proof`) of `σ` are chosen, and the holomorphy
hypothesis supplies a normalized presentation of `N(τ, ξ, ·)` regular at `u s`. On the
intersection of the convergence chambers given by the hypotheses, the integral identities and
the agreement of the normalizing factors are exactly the hypotheses of
`normalizedHolomorphicAt_of_pullbackComparison`, applied with the affine map
`(flattenOuter S, v)`.
