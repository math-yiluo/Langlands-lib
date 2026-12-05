import Langlands.Geometry.Building.TameDescent.BuildingIsoComparison
import Langlands.Geometry.Building.TameDescent.EquivariantRigidityProof

/-! # Automorphisms and the Weil comparison of buildings -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Geometry.Building

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ValuationBuildingData

variable {F K : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {H : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom H.X.hom]

/-- Inverting a building isomorphism equivariant along a group equivalence inverts the
equivariance as well. -/
theorem equivariantBuildingIso_symm {B : ValuationBuildingData G} {C : ValuationBuildingData H}
    {Φ : B.ReducedBuilding ≃ C.ReducedBuilding} (e : rationalPoints G ≃* rationalPoints H)
    (hΦ : IsEquivariantBuildingIso B C e.toMonoidHom Φ) :
    IsEquivariantBuildingIso C B e.symm.toMonoidHom Φ.symm := by
  have he (h : rationalPoints H) (y : C.ReducedBuilding) :
      Φ.symm (h • y) = e.symm h • Φ.symm y := by
    apply Φ.injective
    rw [Equiv.apply_symm_apply, hΦ.2]
    change h • y = e (e.symm h) • Φ (Φ.symm y)
    rw [MulEquiv.apply_symm_apply, Equiv.apply_symm_apply]
  refine ⟨⟨?_, ?_, ?_⟩, he⟩
  · intro Y
    simpa only [Φ.image_symm_image] using (hΦ.1.isFacet_image_iff (Φ.symm '' Y)).symm
  · intro Y
    simpa only [Φ.image_symm_image] using (hΦ.1.isApartment_image_iff (Φ.symm '' Y)).symm
  · intro h
    obtain ⟨h₀, a, ha⟩ := hΦ.1.exists_affineEquiv 1
    refine ⟨e.symm (h * h₀⁻¹), a.symm, fun y => ?_⟩
    have hchart : Φ.symm (C.translatedApartmentMap h₀ y) =
        B.apartmentMap (a.symm y) := by
      rw [Equiv.symm_apply_eq, ← B.translatedApartmentMap_one, ha,
        AffineEquiv.apply_symm_apply]
    change Φ.symm (C.translatedApartmentMap h y) = e.symm (h * h₀⁻¹) • B.apartmentMap (a.symm y)
    rw [← hchart, ← he, ← C.translatedApartmentMap_mul, inv_mul_cancel_right]

end ValuationBuildingData

namespace KPBuildingAssignment

variable (𝔅 : KPBuildingAssignment.{u}) (hV : 𝔅.IsValid)
  (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  (H : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom H.X.hom]
  (hH : IsConnectedReductive H)

include hV

private theorem equivariantBuildingIso_aut_unique (α : Aut H)
    (p q : Equiv.Perm (𝔅.building F H hH))
    (hp : ValuationBuildingData.IsEquivariantBuildingIso (𝔅.buildingData F H hH)
      (𝔅.buildingData F H hH) (rationalPoints.map α.asIso.hom) p)
    (hq : ValuationBuildingData.IsEquivariantBuildingIso (𝔅.buildingData F H hH)
      (𝔅.buildingData F H hH) (rationalPoints.map α.asIso.hom) q) :
    p = q := by
  let e : rationalPoints H ≃* rationalPoints H := isoPointsEquiv α.asIso (Over.mk (𝟙 _))
  have hq' := ValuationBuildingData.equivariantBuildingIso_symm e (show
    ValuationBuildingData.IsEquivariantBuildingIso (𝔅.buildingData F H hH)
      (𝔅.buildingData F H hH) e.toMonoidHom q from hq)
  have h := equivariantBuildingAutomorphism 𝔅 hV F H hH (p.trans q.symm)
    ⟨hp.1.trans hq'.1, fun g y => by
      change q.symm (p (g • y)) = g • q.symm (p y)
      rw [hp.2, hq'.2]
      change e.symm (e g) • q.symm (p y) = _
      rw [MulEquiv.symm_apply_apply]⟩
  ext y
  have hy := Equiv.congr_fun h y
  exact q.symm.injective (hy.trans (q.symm_apply_apply y).symm)

/-- Scheme automorphisms induce a building action through isomorphism comparison and
rigidity. -/
theorem exists_equivariantBuildingAction_of_aut {Θ : Type u} [Group Θ]
    (θ : Θ →* Aut H) :
    ∃ τ : Θ →* Equiv.Perm (𝔅.building F H hH),
      ∀ t, ValuationBuildingData.IsEquivariantBuildingIso (𝔅.buildingData F H hH)
        (𝔅.buildingData F H hH) (rationalPoints.map (θ t).asIso.hom) (τ t) := by
  let B := 𝔅.buildingData F H hH
  let comparison (t : Θ) := B.isoComparison B (θ t).asIso
  let p (t : Θ) := (comparison t).equiv
  have hp (t : Θ) := (comparison t).isEquivariantBuildingIso
  refine ⟨{ toFun := p, map_one' := ?_, map_mul' := ?_ }, hp⟩
  · refine equivariantBuildingIso_aut_unique 𝔅 hV F H hH (θ 1) _ _ (hp 1)
      ⟨ValuationBuildingData.isBuildingIso_refl _, fun g y => ?_⟩
    rw [map_one]
    change g • y = rationalPoints.map (𝟙 H) g • y
    simp [rationalPoints.map_apply]
  · intro s t
    refine equivariantBuildingIso_aut_unique 𝔅 hV F H hH (θ (s * t)) _ _ (hp (s * t))
      ⟨(hp t).1.trans (hp s).1, fun g y => ?_⟩
    change p s (p t (g • y)) = rationalPoints.map (θ (s * t)).asIso.hom g • p s (p t y)
    rw [(hp t).2, (hp s).2, map_mul, Aut.mul_asIso, Iso.trans_hom]
    simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc, p]

end KPBuildingAssignment

end Langlands.Geometry.Building
