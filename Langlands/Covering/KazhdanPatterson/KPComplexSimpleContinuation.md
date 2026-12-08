# A continuation of the Jacquet integral across the wall of a simple reflection

Module `Langlands.Covering.KazhdanPatterson.KPComplexSimpleContinuation`, namespace
`Langlands.KazhdanPatterson.SimpleContinuation`.

Let `τ = (i j)`, `j = i + 1`, be a simple reflection of `S_r`, `w₀` the longest element and
`w₁ = w₀ τ` (`SimpleStages.cofactor i j`). For `h` in the principal series of the characters
`χ_c(z) = (z/|z|)^{k_c} |z|_ℂ^{t_c}` (`kpComplexCharacterFamily k t`), the module
`KPComplexSimpleStages` writes the Jacquet integral `J h` (`kpComplexCoordinateJacquetIntegral`)
in stage coordinates `(y, X)`:

`J h = ∫_X χ̄(X) ∫_y ē(y) h(chart y · g_X) dy dX`,   `g_X = w₁⁻¹ n_{w₁}(X)`,

where `chart y = s(1 + y E_ij)` (`ComplexSwapJacquet.chart`), `ē(y) = traceChar (-y)`, and
`∫_X χ̄(X) F(g_X) dX` is `∫ stageIntegrand w₁ F X dX`. For `Re(tᵢ - tⱼ) > 0` the inner integral
converges absolutely for every vector `h` of the principal series (`exists_decay_fiber`). This
module replaces it by one integration by parts in `y`. The differentiated inner integrand
`ē(y) ∂_y h(chart y · g)` is bounded by `C (1 + |y|)^{-(3 + 2 Re(tᵢ - tⱼ))}` (`exists_decay_chart`),
so it is integrable in `y` for `Re(tᵢ - tⱼ) > -1/2`. Integrability on the product of all stage
coordinates holds under the shifted dominance condition of `SimpleIntegrability.integrable_chartDeriv`
in the module `KPComplexSimpleIntegrability`. The integration by parts and the evaluation of the
continuation of an intertwined vector are computations of this module, built on the rank-one
identities of `KPComplexRegularizedTate`. The module `KPComplexSimpleJacquetFunctionalEquation`
applies them to prove the functional equation of Kazhdan–Patterson, *Metaplectic forms*, §I.6,
Theorem I.6.6, for a simple reflection. Integrals over `ℂ` are for `complexStandardMeasure.measure`, which
is `Langlands.LocalFactor.ComplexTate.measure`, twice Lebesgue measure
(`SimpleStages.complexStandardMeasure_measure`).

## Definitions

* `chartDeriv hj h g y = lineDeriv ℝ (y ↦ h(chart y · g)) y 1`, the derivative of
  `y ↦ h(chart y · g)` in the real direction `1`.
* `continuation hj h = (4πi)⁻¹ ∫_X stageIntegrand w₁ (g ↦ ∫_y ē(y) · chartDeriv hj h g y dy) X dX`,
  with the outer integral for `kpComplexCoordinateMeasure (InversionRoot w₁)`. Both integrals are
  Bochner integrals, so `continuation hj h` is defined for every `h`.

## Real powers and the kernel

* `rpow_neg_le_two_rpow_mul`, `one_le_two_rpow_mul`: comparisons of `x^{-q}` with
  `(1 + x)^{-q}` for `x ≥ 1` and for `0 ≤ x ≤ 1`.
* `exists_hasDerivAt_kernel`: the kernel `K(v) = (v/|v|)^d |v|^{2σ-2}`
  (`ComplexRegularizedTate.kernel d σ`) is differentiable along every real line `t ↦ v + t e`
  at `v ≠ 0`, with derivative bounded by `(|d| + |2σ - 2 - d|) |e| |v|^{2 Re σ - 3}`.

## Decay along the chart

* `exists_bound_apply_mul`: for a smooth function `h` on `GL_r(ℂ)` (an element of a principal
  series) and a smooth curve `T`, the values `h(T w · g)` and the derivatives in `w` are bounded
  for `w` and `g` in compact sets.
* `apply_chart_mul_eq`: for `y ≠ 0`,
  `h(chart y · g) = (-1)^{kᵢ} K(y) h((1 + y⁻¹ E_ji) g)` with `K = kernel (kⱼ - kᵢ) (tⱼ - tᵢ)`,
  by `ComplexSwapJacquet.chart_eq_mul` and `SimpleFiber.principalSeriesCharacter_chartTorus`.
* `contDiff_apply_chart_mul`, `contDiff_apply_lowerChart_mul`: `y ↦ h(chart y · g)` and
  `w ↦ h((1 + w E_ji) g)` are smooth.
* `exists_decay_chart`: if `Re(tᵢ - tⱼ) ≥ -1` and `g` ranges over a compact set, then

  `|h(chart y · g)| ≤ C (1 + |y|)^{-(2 + 2 Re(tᵢ - tⱼ))}`,
  `‖∇_y h(chart y · g)‖ ≤ C (1 + |y|)^{-(3 + 2 Re(tᵢ - tⱼ))}`.

  For `|y| ≤ 1` this is `exists_bound_apply_mul`; for `|y| ≥ 1` it follows from
  `apply_chart_mul_eq`, the bound of `exists_hasDerivAt_kernel`, and the boundedness of `h` and
  its derivative along `(1 + w E_ji) g` for `|w| ≤ 1`.
* `exists_decay_fiber`: the same at a single `g`, for `h(chart y · g)` and `chartDeriv hj h g y`
  with the exponent `-(2 + 2 Re(tᵢ - tⱼ))`.
* `chartDeriv_eq`, `hasLineDerivAt_chartDeriv`, `continuous_chartDeriv`, `norm_chartDeriv_le`:
  `chartDeriv` is the Fréchet derivative applied to `1`, it is a line derivative, it is
  continuous in `y`, and it is bounded by the norm of the Fréchet derivative.

## The continuation

* `integral_traceChar_neg_mul_chartDeriv`: for `Re(tᵢ - tⱼ) > 0` and every `g`,

  `∫_y ē(y) chartDeriv hj h g y dy = 4πi ∫_y ē(y) h(chart y · g) dy`,

  by `ComplexRegularizedTate.integral_traceChar_neg_mul_deriv`, whose integrability hypotheses
  come from `exists_decay_fiber`.
* `continuation_eq`: for `h` in the principal series of `(k, t)` with `Re(tᵢ - tⱼ) > 0` whose
  Jacquet integrand is integrable, `continuation hj h = J h`. Proof: write `J h` in stage
  coordinates (`SimpleStages.kpComplexCoordinateJacquetIntegral_eq_stages`) and replace each
  inner integral by the previous identity.
* `continuation_intertwiningIntegral`: for `f` in the principal series of `(k, s)` with
  `0 < Re(sᵢ - sⱼ) < 1/2` whose Jacquet integrand is integrable,

  `continuation hj (I_τ f) = (-1)^{kᵢ} γ(kᵢ - kⱼ, sᵢ - sⱼ) J f`,

  where `I_τ f = kpComplexIntertwiningIntegral (Equiv.swap i j) f` and
  `γ = ComplexRegularizedTate.gammaFactor`. Proof: by `SimpleFiber.intertwiningIntegral_chart_mul`,
  `y ↦ I_τ f(chart y · g)` is `(-1)^{kᵢ}` times the convolution of `y ↦ f(chart y · g)` with the
  kernel `K = kernel (kᵢ - kⱼ) (sᵢ - sⱼ)`; its line derivative is the convolution of `K` with
  `chartDeriv hj f g` (`ComplexRegularizedTate.hasLineDerivAt_kernel_conv`), and
  `ComplexRegularizedTate.integral_traceChar_neg_mul_kernel_conv_deriv` evaluates the inner
  integral as `(-1)^{kᵢ} γ · 4πi ∫_y ē(y) f(chart y · g) dy`. The stage decomposition of `J f`
  finishes the proof.
* `kpComplexJacquetFactor_swap`: the factor of the functional equation for `τ = (i j)`,
  `kpComplexJacquetFactor (Equiv.swap i j) k s`, equals `(-1)^{kᵢ} γ(kᵢ - kⱼ, sᵢ - sⱼ)`: `(i, j)`
  is the only inversion of `τ`, and the epsilon and `L`-factors of the definition combine into
  `gammaFactor`.
* Auxiliary: `stageIntegrand_const_mul`, `four_pi_I_ne_zero`.
