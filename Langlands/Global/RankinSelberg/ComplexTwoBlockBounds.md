# Bounds on the open cell

Module `Langlands.Global.RankinSelberg.ComplexTwoBlockBounds`, namespace
`Langlands.Global.RankinSelbergGlobal.ComplexTwoBlockBounds`. It states no `Prop`-valued statement.
`ht(g) = complexMatrixHeight g` is Jacquet's matrix height `∑ |g_ij|² + |(g⁻¹)_ij|²`. It is not
the parabolic height power `H(g)^s = heightPower ℂ r t s g` of the paired pages
`ComplexTwoBlockLeviIwasawa` and `ComplexTwoBlockContinuation`.

## Heights

- `sum_norm_sq_row_unitary`, `norm_entry_le_one_of_unitary`, `complexMatrixHeight_unitary_le`:
  unitary matrices have rows of norm `1`, entries of modulus at most `1` and `ht` at most `2n²`.
- `sum_block_le`, `levi₁_apply`, `levi₁_inv_apply`, `height_levi_le`: the blocks of the Levi part
  `m(g)` and their inverses are diagonal blocks of `b(g) = g κ̂(g)⁻¹` and of `b(g)⁻¹`, so
  `ht(m_i(g)) ≤ ht(b(g))`.
- `max_height_borelPart_le`, `max_height_levi_le`: by submultiplicativity of `max(1, ht)`
  (`ComplexJacquet.max_complexMatrixHeight_mul_le`), `max(1, ht(m_i(g))) ≤ 2N² max(1, ht(g))`.

## The open cell

With `ρ(Y) = 1 + ∑ |Y_ij|²` (`rho`):

- `openCellWeyl_mem_unitary`, `sum_norm_sq_openCellUnipotent`, `complexMatrixHeight_openCellUnipotent`,
  `max_height_openCell_le`: `ht(u'(Y)) = 2N + 2 ∑ |Y_ij|²` and `max(1, ht(w u'(Y))) ≤ 4N³ ρ(Y)`.
- `leviModulus_openCell_le`: `δ_P(m(w u'(Y))) ≤ ρ(Y)^(-N)`, from
  `OpenCell.leviModulus_openCell`, `OpenCell.norm_det_levi_one_sq` and
  `OpenCell.one_add_sum_norm_sq_le_det`.
- `exists_inducedSection_bound`: for compact sets `Q₁`, `Q₂` of exponents there are `C ≥ 0` and
  `M : ℕ` with `‖f_q(g)‖ ≤ C δ_P(m(g))^(1/2) max(1, ht(g))^M` for all `q₁ ∈ Q₁`, `q₂ ∈ Q₂` and
  all `g`, where `f_q = inducedSection μ a hφ q₁ q₂` (expansion `sectionMap_expand` and
  `exists_leviFunctional_bound`).
- `continuous_openCellUnipotent`, `continuous_openCell`, `continuous_log_leviModulus`,
  `continuous_heightPower`: continuity in `X` and in `g`.

## Integrability

`rho_columnsMatrix`, `one_add_norm_sq_le_rho`, `integrable_rho_rpow`: for `k > (r+1)(t+1)`,
`X ↦ ρ(columnsMatrix X)^(-k)` is integrable for `columnMeasure μ r t`, since
`(1 + ‖X‖)² ≤ 2ρ` and `(1 + ‖x‖)^(-2k)` is integrable on a real space of dimension
`2(r+1)(t+1) < 2k` (Mathlib's `integrable_one_add_norm`).

The estimates are internal; they make precise the absolute convergence for `Re s` large in Shahidi,
*On certain L-functions*, Amer. J. Math. 103 (1981), proof of Theorem 5.1, p. 352.
