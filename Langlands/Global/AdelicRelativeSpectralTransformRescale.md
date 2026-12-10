# Rescaling the measure of an `L²` space

The module `Langlands.Global.AdelicRelativeSpectralTransformRescale` collects elementary facts
about `L²` spaces of two proportional measures, and a variance identity in inner product
spaces. It depends only on Mathlib. The scale form of the spectral transform on `[G]` uses them
(modules `AdelicRelativeSpectralTransformScaleCharts`,
`AdelicRelativeSpectralTransformWeylSymmetry`, `AdelicRelativeSpectralTransformScaleFamilies`).

## Proportional measures

Throughout, `ν = c • μ` with `c : ℝ≥0∞`, `c ≠ ∞`, and `E` is a complex inner product space.

- `memLp_of_eq_smul`: an element of `L²(μ; E)` is square integrable for `ν`
  (`MemLp.smul_measure`).
- `ae_le_of_eq_smul`: `ae ν ≤ ae μ`, i.e. null sets of `μ` are null for `ν`. Only `hν` is
  needed, not `c ≠ ∞`.
- `inner_toLp_of_eq_smul`: the identity on functions multiplies `L²` inner products by
  `c.toReal`, by `integral_smul_measure`.
- `lpRescale hc hν : Lp E 2 μ →L[ℂ] Lp E 2 ν` is the identity on functions as a continuous
  linear map. It is bounded because `‖f‖_ν = c.toReal^{1/2} ‖f‖_μ`.
  `coeFn_lpRescale` says that it is the identity on functions `ν`-almost everywhere, and
  `inner_lpRescale` that `⟪lpRescale f, lpRescale g⟫ = c.toReal ⟪f, g⟫`.
- `lpTransport J hc hν : Lp E 2 μ →L[ℂ] Lp E' 2 ν` is `lpRescale` composed with
  `f ↦ J ∘ f` for a continuous linear map `J : E →L[ℂ] E'` (`ContinuousLinearMap.compLpL`).
  `coeFn_lpTransport` says that it is `a ↦ J (f a)` almost everywhere. By
  `inner_lpTransport`, if `⟪J x, J y⟫ = s ⟪x, y⟫` for all `x, y` then
  `⟪lpTransport J f, lpTransport J g⟫ = (c.toReal s) ⟪f, g⟫`.

## Two facts about `L²`

- `lp_coeFn_finset_sum`: the function of a finite sum of elements of `L²` is almost everywhere
  the sum of their functions. The proof is by induction on the finset, using `Lp.coeFn_add`.
- `inner_toLp_eq_integral`: for square-integrable `f, g : α → ℂ`,
  `⟪f, g⟫_{L²} = ∫ conj f · g` (`MeasureTheory.L2.inner_def` with `MemLp.coeFn_toLp`).

## The variance identity

`eq_sum_of_norm_sq_sum_eq`: let `q_i > 0` with `∑ q_i = 1`, and let `u_i` be vectors of a
complex inner product space with `‖∑ q_i u_i‖² = ∑ q_i ‖u_i‖²`. Then `u_i = ∑ q_j u_j` for every
`i`. Writing `ū = ∑ q_j u_j`, the weighted variance `∑ q_i ‖u_i - ū‖²` equals
`∑ q_i ‖u_i‖² - ‖ū‖²`, which is `0`. Each of its terms is nonnegative, so each vanishes, and
`q_i > 0` gives `u_i = ū`.

`ae_eq_of_integral_mul_conj_sum_eq` is the `L²` form: let `f` and `θ_j` be square integrable,
let `f = ∑ q_j θ_j` pointwise, with `q_j > 0` and `∑ q_j = 1`, and let
`∫ conj f · f = ∑ q_j ∫ conj θ_j · θ_j`. Then `f = θ_i` almost everywhere for every `i`. The
proof applies `eq_sum_of_norm_sq_sum_eq` to the classes `u_j` of the `θ_j` in `L²`, using
`inner_toLp_eq_integral` and `lp_coeFn_finset_sum` to identify `∑ q_j u_j` with the class of
`f`.
