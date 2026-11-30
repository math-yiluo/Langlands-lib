import Langlands.Geometry.Building.KPMinimalCongruentMoyPrasadTransport
import Langlands.Geometry.Building.KPMinimalCongruentCentralizerStatements

/-! # Apartment independence of the minimal congruent Moy–Prasad groups

Two apartment presentations `x ∈ A(S)` and `x' ∈ A(S')` of the same point of the reduced
building over `K = F^ur`, related by an inner automorphism `g` of `H` carrying `S` to `S'`,
give the same group `G(K)ᵐᶜ_{x,r}`: transport along the comparison of building data, then
equivariance under conjugation by `g⁻¹`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.Geometry.Building

/-- **Apartment independence** (KP Propositions 7.3.17 and 7.6.4 for the minimal congruent
torus term): two apartment presentations of the same point of the building over `K = F^ur`
give the same group `G(K)ᵐᶜ_{x,r}`. -/
theorem minimalCongruentMoyPrasadApartmentIndependence :
    MinimalCongruentMoyPrasadApartmentIndependenceStatement.{u} := by
  intro F _ _ _ _ H _ B B' hT hT' x x' hsame r
  obtain ⟨g, e, he, hx⟩ := hsame
  have hmap := B.map_minimalCongruentMoyPrasad_comparison B' e (H.innerIso g) he hT hT' x r
  rw [rationalPoints_map_innerIso] at hmap
  have hy : B'.apartmentMap x' =
      g⁻¹ • B'.apartmentMap (B.apartmentComparison B' e (H.innerIso g) he x) := by
    rw [← B.buildingComparison_apartmentMap B' e (H.innerIso g) he x, hx, inv_smul_smul]
  rw [← B'.minimalCongruentMoyPrasad_map_conj hT' g⁻¹ _ x' hy r, ← hmap, Subgroup.map_map]
  conv_lhs => rw [← Subgroup.map_id (B.minimalCongruentMoyPrasad hT x r)]
  congr 1
  refine MonoidHom.ext fun k => ?_
  simp [mul_assoc]

end Langlands.Geometry.Building
