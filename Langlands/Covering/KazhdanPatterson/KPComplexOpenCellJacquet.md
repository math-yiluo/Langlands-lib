# The open-cell family along the Jacquet integral

The module `Langlands.Covering.KazhdanPatterson.KPComplexOpenCellJacquet` (namespace
`Langlands.KazhdanPatterson.KPComplexOpenCell`) evaluates the flat family `openCellSection k ε φ`
of `Langlands.Covering.KazhdanPatterson.KPComplexOpenCellSection` along the Jacquet integral of
`Langlands.Covering.KazhdanPatterson.KPComplexJacquetFunctionalEquationStatement`, and shows that a
suitable member of the family has an entire Jacquet integral that does not vanish at a given
parameter. Its main result is `exists_jacquetIntegral_ne_zero`.

The Jacquet integral `kpComplexCoordinateJacquetIntegral f` integrates
`kpComplexCoordinateJacquetIntegrand f x = ē(∑ᵢ x_{i,i+1}) · f(w₀⁻¹ n(x))` over the coordinates
`x` of the upper unipotent group, indexed by the inversion roots of `Fin.revPerm` (the pairs
`p < q`, `isInversionRoot_revPerm`).

## The points `w₀⁻¹ n(x)`

- `jacquetPoint x` is `w₀⁻¹ n(x)`, with `w₀` the permutation matrix of `Fin.revPerm` and `n(x)` the
  upper unipotent matrix with coordinates `x`; `unipotentEntry x p q` is the entry `(p, q)` of
  `n(x)` and `jacquetPoint_entry` the entry `(i, j)` of `w₀⁻¹ n(x)`. The point depends continuously
  on `x` (`continuous_jacquetPoint`).
- The rows `m, …, r - 1` of `w₀⁻¹ n(x)` are the rows `r - 1 - m, …, 0` of `n(x)`. Reversing them
  by the involution `tailReverse m` gives an upper triangular block, so
  `tailMinorWith_jacquetPoint` computes a minor of these rows, in columns for which the reversed
  block is triangular, as `sign(tailReverse m)` times the product of its diagonal entries
  (`Matrix.det_permute` and the determinant of a triangular matrix).
- `tailMinor_jacquetPoint`: `tailMinor m (w₀⁻¹ n(x)) = sign(tailReverse m)`, since the diagonal
  entries of `n(x)` are `1`. Hence `w₀⁻¹ n(x)` lies in the open cell (`isCell_jacquetPoint`) and
  `cellRatio m (w₀⁻¹ n(x)) > 0` (`cellRatio_jacquetPoint_pos`).
- `cellCoord_jacquetPoint`: the Cramer coordinates satisfy `cellCoord (w₀⁻¹ n(x)) = x`. For the
  root `(a, b)` the numerator minor, in the columns `0, …, a - 1, b`, is triangular after the
  reversal with last diagonal entry `x_{a,b}`, and the denominator is `sign(tailReverse m)`.

## The Jacquet integrand and integral of the family

- `jacquetCharacter x = ē(∑ᵢ x_{i,i+1})`, continuous and equal to `1` at `x = 0`.
- `jacquetWeight k ε s x = jacquetCharacter x · ∏_m smoothTransition(cellRatio m (w₀⁻¹ n(x)) - ε_m) ·
  covariantFactor k s (w₀⁻¹ n(x))`.
- `jacquetIntegrand_openCellSection`: the Jacquet integrand of `openCellSection k ε φ s` is
  `φ(x) · jacquetWeight k ε s x`, because `w₀⁻¹ n(x)` is in the open cell and its Cramer
  coordinates are `x`.
- `continuous_jacquetWeight`: the weight is jointly continuous in `(s, x)`; it is entire in `s` for
  fixed `x` (`differentiable_jacquetWeight`), since `s` enters only through the powers
  `Hᵢ^{sᵢ + (r-1)/2 - i}` with `Hᵢ > 0`.
- `jacquetIntegral_openCellSection`: for a bump function `f : ContDiffBump 0`, the integrand of
  `openCellSection k ε f s` is integrable for every `s`, and `s ↦` its Jacquet integral is entire.
  The proof applies `Langlands.Analysis.dominatedHolomorphicIntegral`: near any `p`, the weight is
  bounded by a constant `C` on the compact set `closedBall p 2 × closedBall 0 f.rOut`, so the
  integrand is dominated by the integrable function `C · f`.

## Nonvanishing

- `half_sq_le_re_conj_mul`: if `‖w - a‖ < ‖a‖ / 2` then `Re(ā w) ≥ ‖a‖² / 2`.
- `jacquetWeight_zero_ne_zero`: if `ε_m < cellRatio m (w₀⁻¹)` for every `m`, then
  `jacquetWeight k ε s 0 ≠ 0`: the cutoff factors are positive there, the phases are nonzero and
  `Hᵢ > 0`.
- `jacquetIntegral_ne_zero_of_near`: if the weight stays within half of `‖jacquetWeight k ε s 0‖`
  of its value `a` at `0` on the ball of radius `f.rOut`, then the Jacquet integral `J` of
  `openCellSection k ε f s` is nonzero. Indeed `Re(ā J) = ∫ f(x) Re(ā · jacquetWeight k ε s x) ≥
  ∫ f · ‖a‖² / 2 > 0`, because `f ≥ 0` is supported in that ball and has positive integral.
- `exists_jacquetIntegral_ne_zero`: for every `k` and `s₀` there are `ε` with all `ε_m > 0` and a
  smooth `φ` such that `s ↦ kpComplexCoordinateJacquetIntegral (openCellSection k ε φ s)` is entire
  and nonzero at `s₀`. The proof takes `ε_m = cellRatio m (w₀⁻¹) / 2`, finds by continuity of the
  weight at `x = 0` (for `s = s₀`) a radius `δ` on which it stays within half its norm at `0`, and
  takes for `φ` a bump function with outer radius `δ`.

The instance `isAddHaarMeasure_kpComplexCoordinateMeasure` records that the coordinate measure is
an additive Haar measure, which the integrability of bump functions requires.
