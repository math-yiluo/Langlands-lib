import Langlands.Geometry.Building.UnramifiedDepth.Finite.LiftFixedBuilding
import Langlands.Geometry.Building.TameDescent.UnramifiedUpperActionComparison

/-! # Matching points of two unramified apartment lifts -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable
open scoped CategoryTheory.MonObj

namespace Langlands.Geometry.Building

variable {F l : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field l] [ValuativeRel l] [TopologicalSpace l]
  [IsNonarchimedeanLocalField l]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {H : GroupScheme (Spec (CommRingCat.of l))} [IsAffineHom H.X.hom]
  {P : ParahoricBuildingData G} {Q : ParahoricBuildingData H}
  {t : P.UnramifiedComparisonTorus} {s : Q.UnramifiedComparisonTorus}
  (A : t.ApartmentLift) (B : s.ApartmentLift)

local notation "Kₗ" => inertiaFixedField l
local notation "Kꜰ" => inertiaFixedField F
local notation "G_K" => baseChanged F (inertiaFixedField F) G
local notation "H_L" => baseChanged l (inertiaFixedField l) H

/-- In a chart comparison intertwining the coefficient actions, a lifted point
of the target is matched by a rational translate of a lifted source point. -/
theorem exists_translated_liftPoint_of_chartIso
    (θ : rationalPoints H_L →* rationalPoints G_K) (hθ : Function.Surjective θ)
    (τ : (Kₗ ≃ₐ[l] Kₗ) → (Kꜰ ≃ₐ[F] Kꜰ))
    (ht : ∀ σ z, θ (rationalConjugate l Kₗ H σ z) =
      rationalConjugate F Kꜰ G (τ σ) (θ z))
    {c : rationalPoints G_K} {a : B.buildingData.Apartment ≃ᵃ[ℝ] A.buildingData.Apartment}
    {E : B.buildingData.ReducedBuilding ≃ A.buildingData.ReducedBuilding}
    (hE : B.buildingData.apartment.IsChartIso A.buildingData.apartment θ c a E)
    (x : P.Apartment) :
    ∃ (q : rationalPoints H) (y : Q.Apartment),
      θ (rationalExtend l Kₗ H q) • E (B.buildingData.apartmentMap (B.e y)) =
        A.buildingData.apartmentMap (A.e x) := by
  obtain ⟨y₀⟩ := (inferInstance : Nonempty Q.Apartment)
  let w := A.buildingData.apartmentMap (A.e x)
  have hfixed : ∀ σ : Kₗ ≃ₐ[l] Kₗ,
      KPApartmentData.galoisQuotientAction l Kₗ s.iT B.apartment
        (B.galoisStable y₀) σ (E.symm w) = E.symm w := by
    intro σ
    have hx := IntegerValuationBuildingData.chartIso_intertwines
      (MaximalUnramified.exists_order_eq_one l) (MaximalUnramified.exists_order_eq_one F)
      hθ (ht σ) hE (B.isChartIso_galoisQuotientAction y₀ σ)
      (A.isChartIso_galoisQuotientAction x (τ σ)) (E.symm w)
    apply E.injective
    exact hx.trans (by
      rw [E.apply_symm_apply]
      exact A.apartmentMap_e_galoisFixed x (τ σ))
  obtain ⟨z, hz⟩ : E.symm w ∈ Set.range B.buildingMap := by
    rw [B.range_buildingMap_eq_galoisFixed y₀]
    exact hfixed
  obtain ⟨q, y, rfl⟩ := Q.toValuationBuildingData.exists_smul_apartmentMap z
  refine ⟨q, y, ?_⟩
  have hPoint := congrArg E hz
  rw [E.apply_symm_apply, B.buildingMap_smul, B.buildingMap_apartmentMap] at hPoint
  have h₁ : E (B.buildingData.apartmentMap (B.e y)) = c • A.buildingData.apartmentMap (a (B.e y)) := by
    simpa only [one_smul, map_one, one_mul] using hE.map_smul_apartmentMap 1 (B.e y)
  rw [h₁, ← mul_smul]
  exact (hE.map_smul_apartmentMap (rationalExtend l Kₗ H q) (B.e y)).symm.trans hPoint

end Langlands.Geometry.Building
