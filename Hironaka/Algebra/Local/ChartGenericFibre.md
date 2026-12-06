# The exceptional divisor of the chart at the generic point

Module `Hironaka.Algebra.Local.ChartGenericFibre`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Let R be regular local, with parameters x generating its maximal ideal 𝔪 and with length equal to dim R. In the xᵣ-chart R′, put P = (xᵢ : i ≤ r). The chart presentation gives R′/𝔪R′ ≅ κ(R)[Yᵢ : i < r] (`IsLocalRing.exists_quotient_map_maximalIdeal_ringEquiv`) and R′/(xᵣ) ≅ (R/P)[Yᵢ : i < r] (`IsLocalRing.exists_quotient_span_algebraMap_x_ringEquiv_chartCenter`). These identifications send the divided coordinates yᵢ = xᵢ/xᵣ to the variables Yᵢ and constants to their classes; they come from the presentation R′ = R[Y]/(xᵣYᵢ − xᵢ) and the equality (xᵣYᵢ − xᵢ, xᵣ) = P·R[Y] (`IsLocalRing.chartRelations_sup_span_C_eq_map_C_chartCenter`). In particular (xᵣ) is prime and contracts to P (`IsLocalRing.comap_span_algebraMap_x_eq_chartCenter`).

The file first records that Pᵐ is spanned by the degree-m monomials in x₀, …, xᵣ (`IsLocalRing.span_image_pow_eq_span_monomials`) and that an element of order exactly m is a combination of degree-m monomials with some coefficient a unit (`IsLocalRing.exists_sum_monomials_unit_coeff`, `IsLocalRing.exists_leading_form`). For f ∈ Pᵐ of order exactly m at 𝔪, `IsLocalRing.exists_transformElem_eq_chartPresentation` represents f/xᵣᵐ by a polynomial of total degree at most m with a coefficient outside 𝔪. Expand f in degree-m monomials in the center coordinates; not all coefficients can belong to 𝔪, and for fixed total degree the divided exponents still distinguish the monomials.

When r is the final index so that P = 𝔪, this polynomial stays nonzero modulo (xᵣ). Consequently a finite-order element cannot gain a further exceptional factor. `IsLocalRing.ordAlong_span_algebraMap_x_map` gives equality of the order of any ideal I and the order of its extension at the prime (xᵣ). The proof uses a minimal-order element and cancels denominators outside that prime. The ideal-order equality here assumes the full center.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Algebra/Local/ChartGenericFibre.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
