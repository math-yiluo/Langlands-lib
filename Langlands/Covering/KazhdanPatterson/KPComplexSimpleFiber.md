# The intertwining integral of a simple reflection on the chart

Module `Langlands.Covering.KazhdanPatterson.KPComplexSimpleFiber`, namespace
`Langlands.KazhdanPatterson.SimpleFiber`.

Let `τ = (i j)`, `j = i + 1`, be a simple reflection of `S_r` and let `f` be a function on
`GL_r(ℂ)` in the principal series of the characters `χ_c(z) = (z/|z|)^{k_c} |z|_ℂ^{s_c}`
(`kpComplexCharacterFamily k s`), that is,

`f(diag(a) u x) = χδ^{1/2}(a) f(x)`  (`principalSeriesCharacter ℂ r (kpComplexCharacterFamily k s) a`)

for diagonal `a` and upper unipotent `u`. This module shows that on the elements
`chart y · g = s(1 + y E_ij) g` (Library `ComplexSwapJacquet.chart`, `s` the matrix of the
transposition) the intertwining integral of `τ`,

`(I_τ f)(x) = ∫_ℂ f(τ⁻¹ n_τ(v) x) dv`  (`kpComplexIntertwiningIntegral (Equiv.swap i j) f x`),

is the convolution, in the variable `y`, of `y ↦ f(chart y · g)` with the homogeneous kernel

`K(u) = (u/|u|)^{kᵢ-kⱼ} |u|^{2(sᵢ-sⱼ)-2}`  (`ComplexRegularizedTate.kernel (k i - k j) (s i - s j)`)

up to the sign `(-1)^{kᵢ}`. Write `ω_α = χᵢ χⱼ⁻¹` for the character of the simple root
`α = (i, j)` attached to the parameter, and `|u|_ℂ = |u|²`. Then the kernel is
`K(u) = ω_α(u) |u|_ℂ⁻¹`. This follows from the calculation of the character on the chart torus
below (`principalSeriesCharacter_chartTorus`, `kernel_eq_chartTorus`). The fiber identity is a
computation of this module. The module `KPComplexSimpleContinuation` uses it to evaluate the
continuation of the Jacquet integral at an intertwined vector.
Integrals over `ℂ` are taken for `Langlands.LocalFactor.ComplexTate.measure`,
twice Lebesgue measure, which equals `complexStandardMeasure.measure`
(`SimpleStages.complexStandardMeasure_measure` in `KPComplexSimpleStages`).

## Inversion on `ℂ`

* `abs_det_fderiv_inv`: the real Jacobian of `u ↦ u⁻¹` at `u` is `|u|⁻⁴`.
* `integral_comp_inv`: `∫ g(v) dv = ∫ |u|⁻⁴ g(u⁻¹) du` for every `g : ℂ → ℂ`, by the change of
  variables formula on `ℂ ∖ {0}` (Mathlib's `integral_image_eq_integral_abs_det_fderiv_smul`;
  the point `0` is a null set).

## The chart

* `swap_eq_permutation`: `Matrix.GeneralLinearGroup.swap ℂ i j` is the permutation matrix of
  `τ`.
* `chart_mul_chart`: `chart v · chart y = (1 + v E_ji)(1 + y E_ij)`, the left factor being the
  Library's `lowerChart v`.
* `chart_mul_transvection`: `chart u · (1 + y E_ij) = chart (u + y)`.

## The character on the chart torus

The Library writes `chart u = diag(…, -1/u, u, …) · (1 - u E_ij) · (1 + u⁻¹ E_ji)` for `u ≠ 0`
(`ComplexSwapJacquet.chart_eq_mul`, with the diagonal factor `chartTorus i j u` and the unipotent
factor `chartUnipotent`).

* `principalSeriesCharacter_chartTorus`: for `u ≠ 0`,

  `χδ^{1/2}(chartTorus i j u) = (-1)^{kᵢ} (u/|u|)^{kⱼ-kᵢ} |u|^{2(sⱼ-sᵢ)-2}`.

  The factors at the positions `c ∉ {i, j}` are `1`; the modulus factors at `i` and `j` give
  `|u|^{-2}` because `j = i + 1`.
* `kernel_eq_chartTorus`: for `u ≠ 0`,

  `|u|⁻⁴ · χδ^{1/2}(chartTorus i j u)⁻¹ = (-1)^{kᵢ} K(u)`.

* Auxiliary: `sq_cpow`, `inv_sq_cpow` (complex powers of `t²` and `t⁻²` for `t > 0`),
  `kpComplexCharacterFamily_apply` (the family at `c : Fin r` is `kpComplexCharacter (k c) (s c)`),
  `direction_ne_zero`.

## The fiber identity

* `intertwiningIntegral_chart_mul`: for `f` in the principal series as above (the hypothesis
  `hcov`; no integrability is assumed, both sides being Bochner integrals) and all `y`, `g`,

  `(I_τ f)(chart y · g) = (-1)^{kᵢ} ∫_ℂ K(u) f(chart (y + u) · g) du`.

  Proof: the single coordinate of `N_τ` turns `I_τ f(chart y · g)` into
  `∫ f(chart v · chart y · g) dv = ∫ f((1 + v E_ji)(1 + y E_ij) g) dv` (`chart_mul_chart`). The
  substitution `v = u⁻¹` (`integral_comp_inv`) gives the weight `|u|⁻⁴`. For `u ≠ 0`, the
  decomposition `chart_eq_mul` and `chart_mul_transvection` give
  `chart (u + y) · g = diag(chartTorus u) · (1 - u E_ij) · (1 + u⁻¹ E_ji)(1 + y E_ij) g`, so the
  covariance of `f` turns the integrand into `|u|⁻⁴ χδ^{1/2}(chartTorus u)⁻¹ f(chart (u + y) g)`,
  which is `(-1)^{kᵢ} K(u) f(chart (y + u) g)` by `kernel_eq_chartTorus`.
