# Lifting families on the relative parameters to Arthur's families

Arthur's spectral transform `spectralTransform` (module `AdelicSpectralTransformProof`, proving
`SpectralTransformStatement` of module `AdelicSpectralTransformStatement`) acts on families over the parameters `i𝔞_{P i}^*`. The transform of
`RelativeSpectralTransformStatement` acts on families over the relative parameters
`i(𝔞_{M i}^G)^*`, which describe `L²([G])` with `[G] = A_G G(F) \ G(𝔸)`. This module
transfers families between the two settings through the decomposition
`𝔞_P^* = (𝔞_M^G)^* ⊕ p^*(𝔞_G^*)` in adapted charts, following Arthur 2005, §7, and
Getz–Hahn 2024, §10.5.

## Generic measure theory

- `dense_span_preimage_topologicalClosure`: in the closure `V` of the span of `S₀`, the
  elements of `S₀` span a dense subspace of `V`.
- `memLp_two_prod_smul`, `integrable_inner_of_memLp`: square integrability of
  `(y, z) ↦ b(z) • f(y)` and integrability of pointwise inner products.
- `ae_ae_symm_of_measurePreserving`, `ae_memLp_slice`: for `χ : X₃ ≃ X₁ × X₂` carrying the
  measure to a product measure, almost-everywhere statements and square integrability pass to
  almost every slice `y ↦ f(χ⁻¹(y, z))`.
- `memLp_productLift`, `inner_productLift`: the product lift `x ↦ b(z) • f(y)`,
  `(y, z) = χ x`, is square integrable and multiplies inner products by `∫ ‖b‖²`.
- `familyProductLift` lifts a family `(Φ_i)` in the same way.
  - `inner_familyProductLift`: the family lift multiplies inner products by `∫ ‖b‖²`.
  - `familyProductLift_ae_intertwined`: intertwining relations `Φ_{i'} ∘ τ = A₀ Φ_i` pass to
    the lift when the maps cover `τ × id` and the operators depend only on the first
    coordinate.
- `ae_exists_slice`, `ae_slice_property`, `ae_slice_intertwined`: almost every slice of a
  square-integrable family is a square-integrable family, and almost-everywhere properties and
  intertwining relations pass to it.
- `inner_familyProductLift_eq_zero`, `inner_familyProductLift_eq_zero_of_slices`: suppose that
  for almost every `z`, every family whose components are the slices of `F` is orthogonal to
  `Ψ`. Then `F` is orthogonal to the lift of `Ψ`.

## Charts

- `measurePreserving_spectralMeasure_prod_of_linearEquiv` and
  `measurePreserving_chart_symm_smul`: a volume-preserving linear chart
  `ℝ^m × ℝ^{nG} ≃ ℝ^n` carries the product of the measures `spectralMeasure` to
  `spectralMeasure n`. For `κ ≠ 0`, its inverse carries `c • spectralMeasure n` to the
  product of `(c κ) • spectralMeasure m` and `κ⁻¹ • spectralMeasure nG`.
- `contDiff_hasCompactSupport_comp_slice`: restricting a smooth compactly supported function
  along `y ↦ L(y, z)` gives a smooth compactly supported function.
- `relativeChart r hG eG er e` is the linear chart `(y, z) ↦ e⁻¹(er y + p^*(eG z))` of
  `IsRelativeParameterChart`. `relativeChartInverse` is its inverse as a measurable
  equivalence. The results `IsRelativeParameterChart.measurePreserving_relativeChart`,
  `.measurePreserving_relativeChartInverse` and `.tendsto_fst_relativeChartInverse` give its
  measure-theoretic properties.
- `realWeylParameter_realCharacterParameterPullback`: the real Weyl map `λ ↦ wλ` of a Weyl
  conjugation fixes the parameters pulled back from `G`. Hence `relativeChart_weyl` and
  `relativeChartInverse_weyl`: in adapted charts the Weyl map is `τ × id`. Also
  `relativeChart_weyl_measurePreserving`: if `τ` preserves Lebesgue measure, so does the Weyl
  map in the coordinates `e`.

## Central invariance of the intertwining operators

`IsImaginaryIntertwiningOperator.apply_add_pullback`: operators `Mop x = M(w, i e(x))` on the
imaginary axis do not change when `e(x)` is translated by a parameter `p^*ν` pulled back from
`G`. It suffices to check this on the dense span of the classes of square-integrable inducing
forms. On such a form, `M(w, λ + p^*ν) = M(w, λ)` for regular `λ`
(`intertwiningOperator_add_parameterRestrict`). Then the defining expansion of
`IsImaginaryIntertwiningOperator` (from `intertwiningSquareIntegrableExpansion`), applied to
the shifted coefficients, gives the same value. So by
`IsImaginaryIntertwiningOperator.apply_relativeChartInverse`, in an adapted chart `M(w, i e(x))`
depends only on the relative coordinate of `x`.

## The relative family lift

The section assumes adapted charts (`IsRelativeParameterChart (p i) eG (er i) (e i)`) and a
function `b` square integrable for `κ⁻¹ • spectralMeasure nG`.

- `relativeFamilyLift` sends a family `Φ` on the relative parameters to the family
  `(L_b Φ)_i(x) = b(z) • Φ_i(y)`, `x = e_i⁻¹(er_i y + p_i^*(eG z))`, in Arthur's space of
  families. Also `relativeFamilyLift_ae`.
- `inner_relativeFamilyLift`: `⟪L_b Φ, L_b Ψ⟫ = (∫ ‖b‖² d(κ⁻¹ • spectralMeasure nG)) ⟪Φ, Ψ⟫`.
- `relativeFamilyLift_mem_symmetricFamilySpace`: the lift of a Weyl-compatible family is Weyl
  compatible in Arthur's sense (`symmetricFamilySpace`). This uses the Weyl maps `τ × id` and
  the central invariance of `Mop`.
- `relativeFamilyLift_isSmoothCompactFamily`: for smooth compactly supported `b`, the lift of a
  smooth compactly supported family is smooth and compactly supported, with coefficients
  `c i j(y) b(z)`.
- `inner_relativeFamilyLift_eq_zero_of_slices`, `ae_relativeSlice_isRelativeSmoothCompactFamily`,
  `ae_relativeSlice_mem_relativeSymmetricFamilySpace`: orthogonality to `L_b Ψ` can be tested on
  slice families. Almost every slice family of a smooth compactly supported (respectively Weyl
  compatible) family in Arthur's sense is smooth and compactly supported (respectively Weyl
  compatible) on the relative parameters.
