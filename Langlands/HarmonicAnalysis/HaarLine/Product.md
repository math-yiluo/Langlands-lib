# The line of Haar measures of a product

This module compares the line of Haar measures of a product of two locally compact groups
with the tensor product of the lines of the factors. It builds the canonical linear
isomorphism `Mes H₁ ⊗ Mes H₂ ≃ Mes (H₁ × H₂)` and proves Fubini's theorem for product tests
read in the lines, and the change-of-Haar law for product integration.

All declarations are in `Langlands.HarmonicAnalysis.HaarLine`. The line `Mes H`, the vectors
`vec H μ`, the coordinates `coord H μ`, the transition factor `c(μ', μ) = haarScalarFactor μ' μ`
and the choice-free integration `integrate H : C_c(H, ℂ) ⊗ Mes H →ₗ ℂ` are those of
`Langlands.HarmonicAnalysis.HaarLine.Basic`.

## Source

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1 (2016),
I.2.4 (p. 35) introduce `Mes(G(F))` as the complex line carried by a Haar measure on `G(F)`.
For a product of groups the source uses, without separate statement, that a pair of Haar
measures on the factors gives the product Haar measure; this module states and proves that
identification of lines for second countable locally compact groups.

## Setting

`H₁` and `H₂` are topological groups that are locally compact, second countable, with Borel
σ-algebras. Second countability makes the product σ-algebra the Borel σ-algebra of
`H₁ × H₂`, so that Mathlib's product measure `μ₁.prod μ₂` of Haar measures is a Haar measure,
and it lets Mathlib's `isMulLeftInvariant_eq_smul` write any left invariant measure finite on
compacts as `c(μ', μ) • μ`.

## Results

- `prodTest f₁ f₂ : C_c(X × Y, ℂ)` is the function `(x, y) ↦ f₁ x * f₂ y`, for compactly
  supported continuous `f₁`, `f₂` on topological spaces `X`, `Y` (`prodTest_apply`).
  `integral_prodTest`: for s-finite `μ₁`, `μ₂`,
  `∫ prodTest f₁ f₂ d(μ₁ × μ₂) = (∫ f₁ dμ₁) (∫ f₂ dμ₂)` (Mathlib's `integral_prod_mul`).
- `haarScalarFactor_eq_of_eq_smul`: on any locally compact group, if `μ' = c • μ` with `μ`
  a Haar measure, then `c(μ', μ) = c`.
- `haarScalarFactor_prod`: `c(μ₁' × μ₂', μ₁ × μ₂) = c(μ₁', μ₁) c(μ₂', μ₂)`, and
  `prod_eq_smul`: `μ₁' × μ₂' = (c(μ₁', μ₁) c(μ₂', μ₂)) • (μ₁ × μ₂)`.
- **`prodLine H₁ H₂ : Mes H₁ ⊗ Mes H₂ ≃ₗ[ℂ] Mes (H₁ × H₂)`** is defined through the
  coordinates of the reference Haar measures `haar` of `H₁`, `H₂` and their product.
  `prodLine_tmul_vec` proves `prodLine (vec μ₁ ⊗ vec μ₂) = vec (μ₁ × μ₂)` for every pair
  of Haar measures, so the isomorphism does not depend on the reference measures, and
  `prodLine_unique` proves that it is the only linear map with this property for one pair
  `(μ₁, μ₂)`.
- `coord_prodLine`: in the coordinate of `μ₁ × μ₂`, `prodLine` is the product of the
  coordinates of `μ₁` and `μ₂`.
- `integrate_prodTest` (Fubini in the lines): for all `x₁ ∈ Mes H₁`, `x₂ ∈ Mes H₂`,
  `integrate (prodTest f₁ f₂ ⊗ prodLine (x₁ ⊗ x₂)) = integrate (f₁ ⊗ x₁) · integrate (f₂ ⊗ x₂)`.
- `integral_prod_haar_change` (change of Haar measure for product integration): for
  `F ∈ C_c(H₁ × H₂, ℂ)`, `∫ F d(μ₁' × μ₂') = c(μ₁', μ₁) c(μ₂', μ₂) ∫ F d(μ₁ × μ₂)`.

## Proofs

`haarScalarFactor_prod` rewrites `μᵢ' = c(μᵢ', μᵢ) • μᵢ` with `isMulLeftInvariant_eq_smul`,
pulls the scalars out of the product measure with Mathlib's `prod_smul_left` and
`prod_smul_right`, and reads off the factor with `haarScalarFactor_eq_of_eq_smul`.
`prodLine_tmul_vec` expands `vec (μ₁ × μ₂)` in the reference product measure and uses
`haarScalarFactor_prod`. `coord_prodLine`, `prodLine_unique` and `integrate_prodTest` write
every vector of a line as its coordinate times `vec μ` and reduce to `prodLine_tmul_vec`;
the last one ends with `integral_prodTest`. `integral_prod_haar_change` combines the change
law `integral_eq_haarScalarFactor_mul` of the basic module with `haarScalarFactor_prod`.
