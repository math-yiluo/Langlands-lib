# Levi-stabilized Jacquet integrals are values of the extended functional

The module `Shahidi/LeviJacquetIntegral` stabilizes Jacquet integrals relative to the Levi
action of `upperUnipotent (n + 1) F × upperUnipotent (m + 1) F` on the radical
`Matrix (Fin (n + 1)) (Fin (m + 1)) F`, by `(u₁, u₂) • a = u₁ a u₂⁻¹`. This module checks
the hypotheses of `actionJacquet_eq_of_cell` (module `CocycleLeviStableJacquet`) for this
action and applies it.

## Results

- `leviUnipotent_compactOpenDirected`: any two compact subgroups of the product of two
  upper unipotent groups are contained in a common compact open subgroup
  (`CompactOpenDirected`). The groups are exhausted by the increasing compact open subgroups
  of `unipotentExhaustion`.
- `leviUnipotent_hasStableHulls`: every compact open additive subgroup of rectangular
  matrices lies in one stable under a given compact subgroup of the Levi unipotent group.
  This is `hasStableHulls_of_continuousSMul` with the continuity of
  `Shahidi/LeviActionContinuity`.
- `leviUnipotent_exists_compactOpen`: the Levi unipotent group has a compact open
  subgroup.
- `leviUnipotent_containsUnipotentConjugations`: the rectangular conjugation
  `x ↦ u₂⁻¹ x u₁` is the Levi action of `(u₂⁻¹, u₁⁻¹)`.
- `leviJacquet_eq_of_cell`: let `π₁`, `π₂` be smooth, the two-block induction of Whittaker
  type, `ℓ₁`, `ℓ₂` nonzero Whittaker functionals of the blocks, and `J` a Whittaker
  functional of the induction that agrees with the Jacquet integral of
  `pairFunctional ℓ₁ ℓ₂` on cell vectors. Then every Levi-stabilized Jacquet integral is
  the value of `J`.
- `leviSwappedJacquet_eq_of_cell`: the same for the swapped Jacquet integral of a function
  `B` on `GL_(m+1+(n+1))(F)` such that `B ∘ swapRank` is the evaluation of a vector `f'` of
  the exchanged induction from `π₂ ⊗ π₁`. The value is `J' f'` for the corresponding
  functional `J'` of the exchanged induction. The proof rewrites the swapped integrand by
  `swappedJacquetIntegrand_eq_swapRank` (module `Shahidi/SwappedJacquetTransport`).

## Use

These identify the Levi-stabilized Jacquet functionals in the Library's definition of the
Levi local coefficient (`IsLeviShahidiLocalCoefficient`, module `Shahidi/LeviLocalCoefficient`)
with Whittaker functionals determined by their values on cell vectors.
