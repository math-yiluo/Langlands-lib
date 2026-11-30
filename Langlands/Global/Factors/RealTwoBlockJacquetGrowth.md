# Uniform growth of the two-block section in the block exponents

Module `Langlands.Global.Factors.RealTwoBlockJacquetGrowth`, namespace
`Langlands.Global.CuspidalPairEisenstein.LocalJacquet.RealTwoBlock`. It states no `Prop`-valued
statement.

## Uniform growth on compact parameter sets

- `one_le_realMatrixHeight`: the matrix height
  `realMatrixHeight h = Σ_{i,j} (h_{ij}² + (h⁻¹)_{ij}²)` of an invertible matrix is at least `1`
  (`RealPlaceRestriction.two_le_realMatrixHeight`).
- `exists_growth_of_isCompact`: a family `W` with `HasLocallyUniformDerivativeGrowth Set.univ W` (from
  `RealGodementSpectralColumn`) is uniformly bounded on every compact set `K` of parameters:
  there are `C ≥ 0` and `M ∈ ℕ` with `‖W q h‖ ≤ C · realMatrixHeight(h)^M` for all `q ∈ K` and all
  `h`. The proof covers `K` by finitely many of the balls of the
  local bound, then takes the sum of the constants and of the exponents.
- `exists_blockMap_growth`, `differentiable_blockMap`: the block coefficients of
  `RealTwoBlockJacquetLevi` have uniform polynomial growth on compact sets of exponents, and they are
  entire in the exponents at every point. Both come from `canonicalJacquetFamily_properties`.

## The Levi coefficient as a finite sum with fixed nodes

`exists_leviMap_sum`: let `φ` be a compact profile of parity `blockCat p₁ p₂`. There are points
`n₁ i ∈ O(r+1)`, `n₂ j ∈ O(t+1)` and compact profiles `e₁ i`, `e₂ j` of parities `p₁`, `p₂` such that,
for all `a`, exponents `z₁`, `z₂`, `k ∈ O(N)` and `m₁`, `m₂`,

  `leviMap a p₁ p₂ z₁ z₂ (profileSlice φ k) m₁ m₂ = Σ_i Σ_j φ(diag(n₁ i, n₂ j) k) · blockMap a p₁ z₁ (e₁ i) m₁ · blockMap a p₂ z₂ (e₂ j) m₂`.

The second slices `κ₂ ↦ φ(diag(κ₁, κ₂) k)` for all `κ₁`, `k` lie in one finite-dimensional space, and
so do the first slices (`finiteDimensional_slices`). `finiteSubspaceInterpolation` gives nodes and
interpolating profiles for each space. The coefficients are applied by linearity (`blockMap_sum`).

## Uniform growth of the section

- `exists_norm_le_of_isCompactProfile`: a profile is bounded, since `O(n)` is compact.
- `exists_twoBlockSection_bound`: for compact sets `K₁`, `K₂` of block exponents there are `C ≥ 0` and
  `M ∈ ℕ` with `‖twoBlockSection a p₁ p₂ ζ₁ ζ₂ φ g‖ ≤ C √δ_P(leviOf g) realMatrixHeight(g)^M` for all
  `ζᵢ ∈ Kᵢ` and all `g`. This follows from the finite sum, the growth of the block coefficients and
  `realMatrixHeight_leviOf_le`.

The content is internal to the formalization of the local two-block Jacquet integral.
