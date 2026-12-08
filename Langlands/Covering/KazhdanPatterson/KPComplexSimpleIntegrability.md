# Integrability of the integrand of the continuation

Module `Langlands.Covering.KazhdanPatterson.KPComplexSimpleIntegrability`, namespace
`Langlands.KazhdanPatterson.SimpleIntegrability`.

Let `τ = (i j)`, `j = i + 1`, `w₁ = w₀ τ` (`SimpleStages.cofactor i j`), and let `h` be in the
principal series of the characters `χ_c(z) = (z/|z|)^{k_c} |z|_ℂ^{t_c}`
(`kpComplexCharacterFamily k t`). The module `KPComplexSimpleContinuation` defines the
continuation of the Jacquet integral

`continuation hj h = (4πi)⁻¹ ∫_X χ̄(X) ∫_y ē(y) ∂₁[h(chart y · g_X)] dy dX`,   `g_X = w₁⁻¹ n_{w₁}(X)`.

This module proves that the integrand `(X, y) ↦ ∂₁[h(chart y · g_X)]` is integrable for the
product of `kpComplexCoordinateMeasure (InversionRoot w₁)` and `complexStandardMeasure.measure`
when `Re(tᵢ - tⱼ) > -1/2` and the real parameter `μ = Re t + (eᵢ - eⱼ)/2` is dominant
(`integrable_chartDeriv`). The derivative in `y` cannot be bounded pointwise by a spherical
function; the proof compares the integrals over `y` instead, using that both sides transform in
the same way under the Iwasawa decomposition `g = diag(a) u κ`.

## The chart and the Iwasawa decomposition

* `rootElement hj z = 1 + z E_ij`; `rootElement_mem`: it is upper unipotent;
  `rootElement_mul_neg`: `(1 - z E_ij)(1 + z E_ij) = 1`.
* `chart_mul_unipotent`: `chart z · u = v · chart (z + u_ij)` for upper unipotent `u`, with `v`
  upper unipotent; `rootElement_mul_diagonal`, `chart_mul_diagonal`:
  `chart z · diag(a) = diag(a ∘ τ) · chart((aⱼ/aᵢ) z)`. These follow the proofs of the
  corresponding private lemmas of `Langlands.Representation.Archimedean.ComplexStrictSwapCovariance`.
* `chart_mul_iwasawa`: `chart y · diag(a) u x = diag(a ∘ τ) v · chart((aⱼ/aᵢ) y + u_ij) x`.
* `apply_chart_mul_iwasawa`: hence for `h` in a principal series with character `χδ^{1/2}`
  (`principalSeriesCharacter`),
  `h(chart y · diag(a) u x) = χδ^{1/2}(a ∘ τ) h(chart((aⱼ/aᵢ) y + u_ij) x)`.
* `norm_fderiv_chart_iwasawa_le`: the norm of the derivative of `y ↦ h(chart y · diag(a) u x)` is
  at most `|χδ^{1/2}(a ∘ τ)| · |aⱼ/aᵢ|` times the norm of the derivative of
  `w ↦ h(chart w · x)` at `w = (aⱼ/aᵢ) y + u_ij`.

## Change of variables

* `exists_lintegral_comp_mul_add`: for `c ≠ 0` there is a constant `K` with
  `∫⁻ F(c y + b) dy = K ∫⁻ F(w) dw` for every measurable `F : ℂ → [0, ∞]` (Mathlib's
  `Measure.map_linearMap_addHaar_eq_smul_addHaar` and translation invariance).

## The spherical majorant

* `shiftParam i j t = μ`, `μ_l = Re t_l + 1/2` for `l = i`, `Re t_l - 1/2` for `l = j`, and
  `Re t_l` otherwise; `shiftParam_sub_re`: `Re(μᵢ - μⱼ) = Re(tᵢ - tⱼ) + 1`.
* `majorant i j t`: the spherical vector `sphericalMajorant` of
  `Langlands.Global.RankinSelbergGlobal.ComplexJacquetChamberConvergence` with parameter `μ`.
  `radialChar_eq`, `majorant_mem`: it lies in the principal series of
  `kpComplexCharacterFamily 0 μ`. `majorant_unitary`, `majorant_mul_unitary`: it is `1` on the
  unitary group and right invariant under it. `majorant_ne_zero`: it does not vanish
  (`norm_principalSeriesCharacter_pos`).
* `norm_principalSeriesCharacter_shiftParam`:
  `|χ_μ δ^{1/2}(a ∘ τ)| = |χ_t δ^{1/2}(a ∘ τ)| · |aⱼ/aᵢ|` for every `k, k'`. This is why `μ` is
  shifted by `(eᵢ - eⱼ)/2`: the extra factor `|aⱼ/aᵢ|` of the derivative bound is absorbed.

## Bounds on the unitary group

* `lintegral_lt_top_of_decay`: a continuous `ψ` with `|ψ(y)| ≤ C (1 + |y|)^{-p}`, `p > 2`, has
  finite lower integral (`ComplexRegularizedTate.integrable_of_decay`).
* `exists_lintegral_fderiv_chart_unitary_le`: for `Re(tᵢ - tⱼ) > -1/2`,
  `∫⁻_y ‖∇_y h(chart y · κ)‖ dy` is bounded for `κ` in the unitary group, by the uniform decay
  `SimpleContinuation.exists_decay_chart` on the compact unitary group.
* `majorantConstant i j hj t = ∫⁻_w |majorant(chart w)| dw`; `lintegral_majorant_chart_unitary`:
  the same integral at `chart w · κ` for unitary `κ`; `majorantConstant_ne_top` (decay of the
  majorant along the chart, `Re(μᵢ - μⱼ) > 1/2`), `majorantConstant_ne_zero`.

## The comparison

* `exists_lintegral_fderiv_chart_le`: for `Re(tᵢ - tⱼ) > -1/2` there is `C < ∞` with

  `∫⁻_y ‖∇_y h(chart y · g)‖ dy ≤ C ∫⁻_y |majorant(chart y · g)| dy`

  for every `g`. Proof: write `g = diag(a) u κ`
  (`ComplexDuality.exists_diagonalUnits_mul_upperUnipotent_mul_unitary`). By
  `norm_fderiv_chart_iwasawa_le` and `exists_lintegral_comp_mul_add`, the left side is at most
  `|χ_t δ^{1/2}(a ∘ τ)| |aⱼ/aᵢ| K ∫⁻_w ‖∇_w h(chart w · κ)‖ dw`, and by
  `apply_chart_mul_iwasawa` for the majorant the right integral is exactly
  `|χ_μ δ^{1/2}(a ∘ τ)| K · majorantConstant`. The two prefactors agree by
  `norm_principalSeriesCharacter_shiftParam`, so `C = (bound on the unitary group) /
  majorantConstant` works.

## Integrability of the continuation integrand

* `stagePoint i j X = w₁⁻¹ n_{w₁}(X)`; `continuous_stagePoint`.
* `continuous_chartDeriv_comp`: `(a, y) ↦ chartDeriv hj h (G a) y` is jointly continuous for
  continuous `G`.
* `integrable_chartDeriv`: for `Re(tᵢ - tⱼ) > -1/2` and `μ` in `kpComplexDominantRegion r`, the
  function `(X, y) ↦ chartDeriv hj h (stagePoint i j X) y` is integrable for the product measure.
  Proof: by Tonelli and the comparison, its `L¹` norm is at most `C` times
  `∫⁻_X ∫⁻_y |majorant(chart y · g_X)| dy dX`, which is the `L¹` norm of the Jacquet integrand of
  the majorant in stage coordinates
  (`SimpleStages.lintegral_kpComplexCoordinateJacquetIntegrand_eq_stages`). That norm is finite
  for dominant `μ` by `integrable_kpComplexCoordinateJacquetIntegrand` of
  `KPComplexJacquetOpenCellBridge` (with `kpComplexCharacterFamily_isPhasePower` and
  `isStrictlyDominant_kpExponent`).
