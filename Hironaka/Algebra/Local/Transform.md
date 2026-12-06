# The birational transform of a marked ideal in the chart: properties

Module `Hironaka.Algebra.Local.Transform`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a coordinate family x in a commutative ring R, write P = (x₀, …, xᵣ) and R′ = R[xᵢ/xᵣ : i < r] ⊆ R[1/xᵣ]. If f ∈ Pᵐ, its controlled transform Tₘ(f) is characterized by xᵣᵐ Tₘ(f) = f in R′ (`algebraMap_pow_mul_transformElem`, `eq_transformElem_of_pow_mul_eq`). For I ⊆ Pᵐ, `transformIdeal_eq_span_range_transformElem` generates the transformed ideal Tₘ(I) by these quotients, and `span_pow_mul_transformIdeal` identifies (xᵣ)ᵐ Tₘ(I) with IR′. Cancellation in R[1/xᵣ], where xᵣ is a unit, gives uniqueness for the element and the ideal.

This characterization proves the product rule with added marks (`transformIdeal_mul`), the sum rule for a common mark (`transformIdeal_sup`, and `transformIdeal_iSup` for arbitrary sums), the power rule T_(mc)(Iᶜ) = Tₘ(I)ᶜ (`transformIdeal_pow`), and Tₘ(Pᵐ) = R′. For fixed center and dividing element the chart ring does not depend on the other generators (`chartRingOf_eq_of_chartCenter_eq`). Replacing the generator of PR′ changes the element transform only by a unit (`exists_unit_mul_transformElem`), and leaves the ideal characterized by (PR′)ᵐ Tₘ(I) = IR′.

For a regular local ring with a regular system of parameters x of length dim R, the map φ : R → R′ is bijective when r = 0, and then (x₀ᵐ)·φ⁻¹(Tₘ(I)) = I (`span_pow_mul_comap_transformIdeal_of_val_eq_zero`). For two coordinates the transform of x₀² + x₁³ at mark two in the x₁-chart is y₀² + x₁, y₀ = x₀/x₁ (`transformElem_sq_add_cube`). When R is regular local of dimension two and x a regular system of parameters, it has order one in the local ring of R′ at the chart origin 𝔪′ = (y₀, x₁) (`ordElem_transformElem_sq_add_cube`): it lies in 𝔪′, and it is not in 𝔪′² because the map to the fraction field of R/(x₀), which kills y₀, sends it to x̄₁ ∉ 𝔪̄²; then PᵏA_P ∩ A = Pᵏ for a maximal ideal P (`mem_pow_of_algebraMap_mem_map_pow`) transfers this to the localization. The example is restated for ℚ⟦x₀, x₁⟧ (`ordElem_transformElem_X_sq_add_X_cube`).

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Algebra/Local/Transform.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
