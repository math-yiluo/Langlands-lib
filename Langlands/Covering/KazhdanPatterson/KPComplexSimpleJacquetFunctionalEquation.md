# The functional equation of the Jacquet integral of `GL_r(ℂ)` for a simple reflection

Module `Langlands.Covering.KazhdanPatterson.KPComplexSimpleJacquetFunctionalEquation`, namespaces
`Langlands.KazhdanPatterson.SimpleFunctionalEquation` (the steps) and `Langlands.KazhdanPatterson`
(the final theorem).

The module proves `kpComplexSimpleJacquetFunctionalEquation :
KPComplexSimpleJacquetFunctionalEquationStatement`: the functional equation of Theorem I.6.6 of
Kazhdan–Patterson (*Metaplectic forms*, Publ. Math. IHÉS 59, 1984, §I.6, printed p. 105) for
`GL_r(ℂ)`, in the case of a simple reflection `τ = (i j)`, `j = i + 1`, and for entire continuations
of the Jacquet integral. It is the fourth assertion of the Library's bundled statement
`KPComplexJacquetFunctionalEquationStatement` for `σ = (i i+1)`, with the continuations restricted
to entire ones (see the page of `KPComplexSimpleJacquetFunctionalEquationStatement`). For
every weight vector `k`, every entire continuation `Λ` of the Jacquet integral for `k`, every entire
continuation `Λ'` for `k ∘ τ⁻¹`, and every flat family `F` for `k` whose member `F 0` is
`U(r)`-finite, there is a nonempty open set `W` of parameters inside the region
`kpComplexIntertwiningRegion τ` of the intertwining integral such that for `s ∈ W`

`Λ' (s ∘ τ⁻¹) (I_τ (F s)) = kpComplexJacquetFactor τ k s · Λ s (F s)`.

Kazhdan and Patterson do not prove the functional equation themselves. On printed p. 105 they
describe it as a special case of the functional equation proved by Jacquet (reference [22] of
their paper) and reformulate that result in their notation. The remark after Theorem I.6.6 gives
an alternative: derive it from the global functional equation of their Theorem II.1.3, which fixes
the factor of proportionality up to a constant, then compute that constant in the case `r = 2`
with a special choice of vector.

The proof here takes neither route. It is a local continuation argument along one complex line
of parameters. An explicit continuation of the Jacquet integral across the wall of `τ` is
compared with the given entire continuations by the identity theorem. The ingredients come from
the modules it imports:

* `KPComplexSimpleContinuation` defines `continuation hj h`, an explicit continuation of the
  Jacquet integral `J h` across the wall `Re(tᵢ - tⱼ) = 0`, by one integration by parts in the
  coordinate of the root `(i, j)`. It proves `continuation_eq` (it equals `J h` where the Jacquet
  integrand is integrable and `Re(tᵢ - tⱼ) > 0`) and `continuation_intertwiningIntegral` (for `f`
  in the principal series of `(k, s)` with `0 < Re(sᵢ - sⱼ) < 1/2` whose Jacquet integrand is
  integrable, `continuation hj (I_τ f) = (-1)^{kᵢ} γ(kᵢ - kⱼ, sᵢ - sⱼ) J f`), and `kpComplexJacquetFactor_swap`
  identifies the factor `kpComplexJacquetFactor τ k s` with `(-1)^{kᵢ} γ(kᵢ - kⱼ, sᵢ - sⱼ)`.
* `KPComplexSimpleIntegrability` proves `integrable_chartDeriv`: the integrand of the continuation
  is integrable on the product of the stage coordinates when `Re(tᵢ - tⱼ) > -1/2` and the shifted
  parameter `shiftParam i j t` is dominant.
* `KPComplexSimpleLineFamily` gives the flat family `lineFamily h₀ u₀` through a vector `h₀`,
  whose members along a line `u₀ + z c` are `h₀ · exp(z · logSph c)`, the `U(r)`-finiteness of
  all members of a flat family (`mem_kFinite`), and the `U(r)`-finiteness of `I_τ f`
  (`intertwiningIntegral_mem`).
* `KPComplexJacquetOpenCellBridge` gives the integrability of the Jacquet integrand at strictly
  dominant parameters (`integrable_kpComplexCoordinateJacquetIntegrand`).

## The continuation as one integral over the product

* The instance `sigmaFinite_kpComplexCoordinateMeasure`: the coordinate measure
  `kpComplexCoordinateMeasure ι` is σ-finite (it is a finite product of Haar measures on `ℂ`).
* `weight i j (X, y) = ē(∑ₚ X_{p,p+1}) · ē(y)`, with `ē` the conjugate of the standard character
  of `ℂ`; `norm_weight`: it has absolute value `1`; `continuous_weight`.
* `continuation_eq_integral_prod`: if `(X, y) ↦ chartDeriv hj h (stagePoint i j X) y` is integrable
  on the product of `kpComplexCoordinateMeasure` (stage coordinates) and the standard measure of
  `ℂ`, then `continuation hj h = (4πi)⁻¹ ∫ weight · chartDeriv` over the product (Fubini).

## The derivative along a line of spherical twists

* `contDiff_chart_mul`: `w ↦ chart w · g` is smooth.
* `chartDeriv_mul_cexp`: for `h₀` in a principal series, a real direction `c` and `z ∈ ℂ`, the
  derivative of `y ↦ h₀(chart y · g) exp(z β(y))`, `β(y) = logSph c (chart y · g)`, is
  `(D h₀ + z · h₀ · β') · exp(z β)` (product rule).

## Holomorphy of the continuation along the line

* `continuous_logSph`, `continuous_chart`, `lineExponent hj c (X, y) = logSph c (chart y · g_X)`
  with `g_X = stagePoint i j X`, and `continuous_lineExponent`.
* `differentiableOn_continuation_mul_cexp`: let `S ⊆ ℂ` be open with `z + i ∈ S` for `z ∈ S`, and
  suppose that for every `z ∈ S` the integrand of the continuation of `h₀ · exp(z · logSph c)` is
  integrable on the product. Then `z ↦ continuation hj (h₀ · exp(z · logSph c))` is holomorphic on
  `S`. By `chartDeriv_mul_cexp` the twisted integrand is `A₁ e^{zβ} + z A₂ e^{zβ}`, where `β` is
  `lineExponent`. Only the sum is known to be integrable; the identity
  `A₂ e^{zβ} = -i (e^{-iβ} Φ(z + i) - Φ(z))`, with `Φ(z)` the integrand at `z` and `|e^{-iβ}| = 1`
  (`β` is real), shows that `A₂ e^{zβ}` and then `A₁ e^{zβ}` are integrable for every `z ∈ S`.
  Each of `∫ A₁ e^{zβ}` and `∫ A₂ e^{zβ}` is then holomorphic on `S` by
  `Langlands.Global.RankinSelbergGlobal.differentiableOn_integral_mul_cexp`.

## Strips and the direction `eᵢ - eⱼ`

* `strip a b = {z : a < Re z < b}`, open (`isOpen_strip`), preconnected (`isPreconnected_strip`) and
  stable under `z ↦ z + i` (`add_I_mem_strip`).
* `rootDirection i j = eᵢ - eⱼ` as a real vector; `rootDirection_bound`: its differences of entries
  lie in `[-2, 2]`; `rootDirection_sub`: the difference at `(i, j)` is `2`.
* `shiftParam_sub`: `Re` of the differences of `shiftParam i j t` are those of `t` plus half those
  of `eᵢ - eⱼ`.

## The entire continuation along the line

* `integrable_jacquetIntegrand`: the Jacquet integrand of a vector of the principal series at a
  dominant parameter is integrable.
* `entireContinuation_eq_continuation`: let `Λ` be an entire continuation for `k` and `h₀` in the
  principal series of `(k, u₀)` with `0 < Re(u₀ⱼ - u₀ᵢ) < 1/2` and `Re(u₀_a - u₀_b) > 2` for the
  other pairs `a < b`. Then `Λ u₀ h₀ = continuation hj h₀`. Proof: let `u(z) = u₀ + z (eᵢ - eⱼ)`,
  so that `lineFamily h₀ u₀ (u z) = h₀ · exp(z · logSph (eᵢ - eⱼ))` (`lineFamily_line`).
  * `z ↦ Λ (u z) (lineFamily h₀ u₀ (u z))` is entire, since `Λ` is an entire continuation and
    `lineFamily h₀ u₀` is a flat family.
  * On the strip `Re σ₀/2 - 1/4 < Re z < 1/2`, `σ₀ = u₀ⱼ - u₀ᵢ`, the hypotheses of
    `integrable_chartDeriv` hold at `u z`, so `z ↦ continuation hj (h₀ · exp(z · logSph (eᵢ - eⱼ)))`
    is holomorphic there (`differentiableOn_continuation_mul_cexp`).
  * On the smaller strip `Re σ₀/2 < Re z < 1/2` the parameter `u z` is dominant, so `Λ` is the
    Jacquet integral there, which equals the continuation by `continuation_eq`.
  * The two holomorphic functions agree near `z = 3/8`, hence on the larger strip by the identity
    theorem (`AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq`). The larger strip contains
    `z = 0`, where `u 0 = u₀` and `lineFamily h₀ u₀ u₀ = h₀` (`lineFamily_self`).

## The region `W`

* `otherPairs i j`: the pairs `a < b` other than `(i, j)`.
* `region i j`: the parameters `s` with `0 < Re(sᵢ - sⱼ) < 1/2` and `Re(s_a - s_b) > 2` for the other
  pairs `a < b`. It is open (`isOpen_region`), contained in `kpComplexIntertwiningRegion τ`
  (`region_subset`: `(i, j)` is the only inversion of `τ`), and consists of dominant parameters
  (`dominant_of_mem_region`).
* `regionPoint i`: `s_l = -3l + 11/4 · [i < l]`; `regionPoint_mem`: it lies in `region i j`, so the
  region is nonempty.
* `swap_lt_swap`: for a pair `a < b` other than `(i, j)`, `(τ a, τ b)` is again such a pair.

## The functional equation

* `functionalEquation_of_mem_region`: for `s₀ ∈ region i j`,
  `Λ' (s₀ ∘ τ) (I_τ (F s₀)) = kpComplexJacquetFactor τ k s₀ · Λ s₀ (F s₀)`. Proof: `F s₀` is
  `U(r)`-finite (`mem_kFinite`), so `I_τ (F s₀)` is a `U(r)`-finite vector of the principal series
  of `(k ∘ τ, s₀ ∘ τ)` (`intertwiningIntegral_mem`). The parameter `s₀ ∘ τ` satisfies the
  hypotheses of `entireContinuation_eq_continuation` (by `swap_lt_swap` for the other pairs), so
  `Λ' (s₀ ∘ τ) (I_τ (F s₀)) = continuation hj (I_τ (F s₀))`. Since `s₀` is dominant, the Jacquet
  integrand of `F s₀` is integrable (`integrable_jacquetIntegrand`), so by
  `continuation_intertwiningIntegral` and `kpComplexJacquetFactor_swap` this is `kpComplexJacquetFactor τ k s₀ · J (F s₀)`, and
  `J (F s₀) = Λ s₀ (F s₀)` because `s₀` is dominant.
* `kpComplexSimpleJacquetFunctionalEquation`: the statement, with `W = region i j` (using
  `τ⁻¹ = τ`).
