# The coefficient relation of the opposite two-block intertwiner

Let `π = twoBlockFactors π₀ π₁` have ranks `m + 1` and `n + 1`, and `τ` the transposition.
The opposite intertwiner `M₂` goes from the swapped induction, on the shape
`permutedShape B₀ τ` of `GL_((m+1)+(n+1))`, back to the doubly swapped induction. The
exchanged pair `π' = twoBlockFactors π₁ π₀` lives on its own two-block shape `B₁` of
`GL_((n+1)+(m+1))`. This module moves `M₂` along the equality of ranks
`(m + 1) + (n + 1) = (n + 1) + (m + 1)` to an intertwiner of the exchanged pair. The
coefficient relation of the exchanged pair (module `CocycleLeviContinuation`) then gives
the relation for `M₂`.

## Identifications

- `inducedIdentityInv`, with `inducedIdentityInv_inducedIdentity` and
  `tensorReindex_inducedEval_inducedIdentityInv`: the inverse of the identity map whose
  target is indexed by a permutation equal to `1`.
- `inducedEval_extendParameter_of_mem`: flat transport does not change values on the
  maximal compact subgroup.
- `exchangedParameter t = (t 1, t 0)`, with `exchangedParameter_sub`,
  `exchangedParameter_sub_swap` and `exchangedParameter_cast` (the parameter `τ t`, read
  on the exchanged shape, is the exchanged parameter).
- `exchangedShape_eq`, `exchangedBlocks_eq`, `exchangedSwap_eq`: the exchanged shape,
  blocks and transposition are the rank transports of the swapped ones.
- `exchangedTensorEquiv`, `exchangedTensorEquiv_symm_reindex`, `exchangedTargetTensor_eq`:
  the coefficient equivalences of the exchanged pair, read through the rank transport and
  the reindexing by the transposition, are the flips of those of the original pair.
- `swapRank_maximalCompactRankCast`: the rank swap undoes the rank cast of the maximal
  compact subgroup.
- `exchangedShahidiVector` and `exchangedVector`: the vector of the exchanged induction at
  `τ t` attached to a vector of the swapped induction at `τ t`.
  `exchangedVector_compactRestriction` says that on the maximal compact subgroup it is the
  rank transport of the given vector.
- `exchangedFunctional_cast`, `shahidiSourceVector_ext`: technical transport lemmas. A
  vector of Shahidi's source induction is determined by its values on the maximal compact
  subgroup.

## Comparison of functionals

- `leviSourceFunctional_exchangedVector`: the source functional of the exchanged pair on
  the exchanged vector is the target functional of the original pair.
- `leviTargetFunctional_exchanged`: the target functional of the exchanged pair on `X`
  equals the source functional of the original pair on a vector `Y` of the doubly swapped
  induction, read through `inducedIdentityInv`, when the values of `Y` on the maximal
  compact subgroup are the rank transports of those of `X`.

## Result

`leviOppositeCoefficientEquation`: let `M₂` be an unnormalized presentation of the opposite
intertwiner for a measure `μ` on `F`. Suppose every unnormalized presentation `P` of the
intertwiner of the exchanged pair satisfies, at its regular points `t'`,
`k Pa(q^{-(t'₀-t'₁)}) L'_{t'}(P(t') f) = Pb(q^{-(t'₀-t'₁)}) Λ_{t'}(f)`, with the functionals
`J` and `J'` exchanged. Then at every `t` where `M₂` is regular at `τ t`,
`k Pa(q^{-(t₁-t₀)}) Λ_t(M₂(τ t) g) = Pb(q^{-(t₁-t₀)}) L'_t(g)`,
with `M₂(τ t) g` read through `inducedIdentityInv`.

## Proof

The presentation `M₂` transported along the rank equality is an unnormalized presentation
of the intertwiner of the exchanged pair with the same regular points and values on the
maximal compact subgroup, by `exists_unnormalizedPresentation_rankShape` (module
`CocycleAdjacentPairTransport`). Apply the hypothesis to it at the exchanged parameter and
to the exchanged vector. Then rewrite both functionals by the two comparison lemmas.
