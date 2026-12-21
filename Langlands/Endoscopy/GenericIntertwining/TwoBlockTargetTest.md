# The target Jacquet family on a box section

Notation: `B₀ = Shahidi.twoBlocks (m+1) (n+1)`, `π = twoBlockFactors π₀ π₁` with central
characters `ω₀`, `ω₁`, `τ` the transposition, `E = permutedShape B₀ τ` the shape `(n+1, m+1)`
with blocks `τ π`, and `μ` an additive Haar measure on `F`. The Jacquet family `Ω'` of the
`BlockModels` induction of `E` is a multiple `κ'` of the Levi target functional, by
`target_eq_mul_leviTargetFunctional` (module `TwoBlockWhittakerTarget`). This module determines
`κ'` from one test section, as `TwoBlockSourceTest` does for the source side.

## Results

- `offDiagonal_mem_iff_upperCoordinates`: an element of the domain of the Jacquet cell of `E`
  has all off-diagonal entries in a set `S ∋ 0` exactly when all entries of its rectangular
  coordinates `upperCoordinates` (module `TwoBlockCellGeometry`) lie in `S`.
- `permutedTwoBlocks_reverse_radicalEntryDimension`: the radical of the reversed exchanged
  shape `(m+1, n+1)` has `(m+1)(n+1)` coordinates.
- `swapRank_blockWeyl_inv_mul_upper`: Shahidi's rank swap carries `w_(m,n)⁻¹ u(Y)` to the cell
  point `twoBlockCellPoint F n m Y` of the exchanged pair.
- `target_coefficient_test`: assume the exchanged Shahidi Jacquet functional
  `J' (-(s 0 - s 1))` is given on cell sections by the Jacquet integral of `ℓ₁ ⊗ ℓ₀` for
  `rectangularMeasure μ (m+1) (n+1)`. Let `Ω'` be a Jacquet family of the induction of `E` for a
  functional `ω'` of its block tensor product, with the measure `μ`. If
  `Ω'_(τ s)(source f) = κ' · leviTargetFunctional J' s f` for all `f`, then
  `κ' · (ℓ₁ ⊗ ℓ₀)(v') = ω₁(-1)^(m+1) · ω'(e'⁻¹ v')` for every vector `v'` of `π₁ ⊗ π₀`, where
  `e'` is the Library's `balancedShahidiTargetTensorEquiv` at `s 0 - s 1`.
- `target_coefficient_test_reindex`: the same constant read through the source tensor product.
  When `ω' = ω ∘ (tensorReindex π τ)⁻¹` for a functional `ω` of the block tensor product of
  `B₀`, then for every vector `v` of `π₀ ⊗ π₁`,

  `κ' · (ℓ₀ ⊗ ℓ₁)(v) = ω₁(-1)^(m+1) · ω(e⁻¹ v)`,

  with `e = balancedShahidiSourceTensorEquiv` at `s 0 - s 1`, as in `source_coefficient_test`.

## Proof

The test section is built in Shahidi's source induction of the exchanged pair `(π₁, π₀)` at
`-(s 0 - s 1)`. It comes from the Library's `twoBlockCellSection` for the indicator of a box of
small entries, and is moved to the induced model of `E` by the inverse of
`balancedTargetChart`. On the Jacquet cell of `E`, `inducedEval_long_inv_mul_permuted` (module
`TwoBlockCellGeometry`) brings in the sign `ω₁(-1)^(m+1)` and the permutation `w_(m,n)⁻¹`.
Then `swapRank_blockWeyl_inv_mul_upper` identifies the evaluation points with the cell points
of the exchanged pair. `JacquetFamily.eval_test_offDiagonal` computes the value of `Ω'`. The
value of the Levi target functional is the Jacquet integral of the section over the box.
Comparing and dividing by the box mass gives `target_coefficient_test`.
`target_coefficient_test_reindex` applies `target_coefficient_test` to the flipped vector
`Shahidi.pairFlip v`. Then `Shahidi.pairFunctional_pairFlip` turns `(ℓ₁ ⊗ ℓ₀)(pairFlip v)` into
`(ℓ₀ ⊗ ℓ₁)(v)`, and `balancedShahidiTargetTensorEquiv_reindex` identifies
`(tensorReindex π τ)⁻¹ (e'⁻¹ (pairFlip v))` with `e⁻¹ v`.
