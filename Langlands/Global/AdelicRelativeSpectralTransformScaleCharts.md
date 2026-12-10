# Rescaled coordinates for the spectral transform on `[G]`

The module `Langlands.Global.AdelicRelativeSpectralTransformScaleCharts` shows how to rescale
coordinates `e` of `𝔞_P^* = X^*(P) ⊗ ℝ` and the weight `β` used to define the induced spaces
`H_P(e, β)` (`inducedHilbertSpace`), so that the new coordinates are adapted to given
coordinates `eG` of `𝔞_G^*` and `er` of `(𝔞_M^G)^*` in the sense of `IsRelativeParameterChart`.
It also shows how the induced spaces and the operators `M(w, λ)` change under the rescaling. The
scale form of the spectral transform on `[G]`
(`Langlands.Global.relativeSpectralTransformScale`, module
`AdelicRelativeSpectralTransformScaleProof`) is reduced to the transform in adapted coordinates
in this way.

## A volume-preserving multiple

`exists_measurePreserving_inv_smul`: for a linear isomorphism
`Θ : ℝ^m × ℝ^{nG} ≃ₗ[ℝ] ℝ^n` there is `a > 0` such that `x ↦ a⁻¹ Θ x` preserves Lebesgue
measure.

Proof. If `n = 0` then `m = nG = 0`, both spaces are points, and `a = 1`. Otherwise the image of
Lebesgue measure under `Θ` is an additive Haar measure on `ℝ^n`, so it is `c • volume` with
`c = addHaarScalarFactor > 0` (uniqueness of Haar measure, `isAddLeftInvariant_eq_smul`). Take
`a = (c⁻¹)^{1/n}`. Scaling by `a⁻¹` multiplies Lebesgue measure on `ℝ^n` by `|a|^n = c⁻¹`
(`Measure.map_addHaar_smul`), so `x ↦ a⁻¹ Θ x` maps Lebesgue measure to
`c⁻¹ c • volume = volume`.

## Rescaled coordinates and weights

For `a ≠ 0`:

- `smulChart e ha` is the coordinate system `x ↦ e(a x)` (`smulChart_apply`). Its inverse is
  `v ↦ a⁻¹ e⁻¹(v)` (`smulChart_symm_apply`), and its dual coordinates are `a` times those of
  `e` (`parameterCoordinates_smulChart`).
- `scaledWeight β a` is the weight `x ↦ a^{-n} β(a⁻¹ x)` on `ℝ^n`, where `n` is the dimension
  of the domain of the chart `e`. By `scaledWeight_spec`, for `a > 0`
  it is again a continuous, compactly supported, nonnegative function of integral `1`; the
  integral is computed by `Measure.integral_comp_inv_smul_of_nonneg`.

## The induced measures and spaces

`inducedL2Measure_smul`: for `a > 0`,
`inducedL2Measure K hKc l μM (smulChart e _) (scaledWeight β a) =
ENNReal.ofReal (a^n)⁻¹ • inducedL2Measure K hKc l μM e β`.
The measure `inducedL2Measure` has density
`β(parameterCoordinates e (H_M(m))) δ_P(m)⁻¹` against `dk dm` on `K × M(F) \ M(𝔸)`. With the
new data the factor `β(...)` becomes `a^{-n} β(a⁻¹ · a · parameterCoordinates e (H_M(m)))`, so
the density is `a^{-n}` times the old one (`withDensity_smul'`).

Let `μ' = c • μ` for the measures `μ = inducedL2Measure .. e β` and
`μ' = inducedL2Measure .. e' β'` of two coordinate systems and weights, with `c ≠ ∞`.

- `lpRescale_mem_inducedHilbertSpace`: the identity on functions `lpRescale` (module
  `AdelicRelativeSpectralTransformRescale`) maps `H_P(e, β)` into `H_P(e', β')`. It maps each
  spanning element, the class of the restriction of a square-integrable induced form, to the
  class of the same restriction. By continuity it then maps the closure of the span into the
  closure of the span.
- `inducedHilbertRescale hc hμ : H_P(e, β) →L[ℂ] H_P(e', β')` is the restricted map.
  `coe_inducedHilbertRescale` and `coeFn_inducedHilbertRescale` say that it is the identity on
  functions, and `inner_inducedHilbertRescale` that it multiplies inner products by `c.toReal`.
- `inducedHilbertRescale_inv`: if moreover `μ = c' • μ'` with `c' ≠ ∞`, rescaling back and
  forth is the identity.

## Transported intertwining operators

`IsImaginaryIntertwiningOperator.transport`: let `Mop` satisfy
`IsImaginaryIntertwiningOperator` for coordinates and weights `(e, β)` of `P` and `(e', β')` of
`P'`. Let `J₁ : H_P(e₁, β₁) → H_P(e, β)` and `J₂ : H_{P'}(e', β') → H_{P'}(e₁', β₁')` be
continuous linear maps that are the identity on functions. Suppose the null sets of the
source measure of `J₁` are null for its target measure, and likewise for `J₂`. Let
`g : ℝ^{n₁} → ℝ^n` satisfy `e₁ x = e (g x)`. Then `x ↦ J₂ ∘ Mop (g x) ∘ J₁` satisfies
`IsImaginaryIntertwiningOperator` for `(e₁, β₁)` and `(e₁', β₁')`. The defining property of
`M(w, λ)` concerns the classes of restrictions of induced forms. `J₁` keeps such a class, `Mop`
at the same parameter `e₁ x = e (g x)` acts as before, and `J₂` keeps the resulting class.
