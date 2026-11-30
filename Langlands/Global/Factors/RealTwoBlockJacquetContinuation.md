# Convergence and holomorphy of the two-block Jacquet integral

Module `Langlands.Global.Factors.RealTwoBlockJacquetContinuation`, namespace
`Langlands.Global.CuspidalPairEisenstein.LocalJacquet.RealTwoBlock`. It states no `Prop`-valued
statement. Its main result is `exists_jacquetIntegral_holomorphic`. Throughout, `X` ranges over
the rectangle coordinates `Fin (t + 1) × Fin (r + 1) → ℝ` with the measure `rectMeasure r t a`, and
`N = r + t + 2`.

## The rectangle coordinates

- `sumSq X = Σ_{i,j} X_(i,j)²`, with `sumSq_nonneg`, `sq_le_sumSq`, `continuous_sumSq`, and
  `norm_sq_le_sumSq`: the square of the sup norm is at most `sumSq X`.
- `finrank_rect`: the rectangle space has dimension `(t+1)(r+1)`.
- `integrable_one_add_sumSq_rpow`: `(1 + sumSq X)^(-γ)` is integrable when `2γ > (t+1)(r+1)`. This
  comes from `integrable_rpow_neg_one_add_norm_sq` (Mathlib's Japanese bracket estimate) and
  `norm_sq_le_sumSq`.

## The integrand bound

- `cellPoint_matrix`, `norm_heightPower`: `‖H(g)^s‖ = δ_P(leviOf g)^(Re s / N)`.
- `norm_jacquetIntegrand_le`: let `ψ` take values of norm `1`, let `C ≥ 0` and `M ∈ ℕ`, and let `f`
  satisfy `‖f(g)‖ ≤ C √δ_P(leviOf g) realMatrixHeight(g)^M` for all `g`. Then for `Re s ≥ 0`

  `‖jacquetIntegrand ℝ r t ψ f s (X)‖ ≤ C (2N)^M (1 + sumSq X)^(M - N/4 - Re s / 2)`.

  The proof uses `realMatrixHeight(w u'(X)) = 2(N + sumSq X) ≤ 2N(1 + sumSq X)`
  (`realMatrixHeight_openCell`), raised to the natural power `M`, and
  `δ_P(leviOf(w u'(X))) ≤ (1 + sumSq X)^(-N/2)` (`leviModulus_leviOf_openCell_le`), raised to the
  nonnegative power `1/2 + Re s / N`. Both exponents must be nonnegative for the bounds to keep
  their direction, hence `M ∈ ℕ` and `Re s ≥ 0`.

## Continuity

`continuous_rectMatrix`, `continuous_openCellUnipotent_val`, `continuous_cellPoint`: `X ↦ w u'(X)`
is continuous into `GL_N(ℝ)`, since `u'(X)⁻¹ = u'(-X)`. `continuous_leviModulus_leviOf` and
`continuous_heightPower` give continuity of `g ↦ δ_P(leviOf g)` and of `g ↦ H(g)^s`.
`continuous_jacquetIntegrand`: the integrand of a two-block section is continuous in `X`.

## Holomorphy in the block exponents

- `differentiable_twoBlockSection`: for exponents depending holomorphically on `w`,
  `w ↦ twoBlockSection a p₁ p₂ (ζ₁ w) (ζ₂ w) φ g` is entire. It is a finite sum of products of block
  coefficients (`exists_leviMap_sum`, `differentiable_blockMap`).
- `differentiable_linePath`: `w ↦ z + w D` is entire.
- `exists_jacquetIntegral_holomorphic`: fix block exponents `z₁`, `z₂`, directions `D₁`, `D₂` and a
  radius `R`. There is `σ ≥ 0` with the following property for `Re s > σ`. For every `|w| < R` the
  integrand of `twoBlockSection a p₁ p₂ (z₁ + w D₁) (z₂ + w D₂) φ` is integrable. The integral is
  holomorphic in `w` on `|w| < R`. On the compact image of the closed disc,
  `exists_twoBlockSection_bound` gives one constant `C ≥ 0` and one exponent `M ∈ ℕ`. Then
  `norm_jacquetIntegrand_le` gives a single integrable dominating function once
  `Re s > 2M + (t+1)(r+1) + 1`. `Langlands.Analysis.dominatedHolomorphicIntegral` then gives
  integrability and holomorphy.

The absolute convergence for `Re s` large is the property of the archimedean local integral used in
Shahidi, *On certain L-functions*, Amer. J. Math. 103 (1981), proof of Theorem 5.1, p. 352
(PDF p. 57). The formalization is internal.
