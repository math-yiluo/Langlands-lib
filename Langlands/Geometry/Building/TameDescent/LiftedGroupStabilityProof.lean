import Langlands.Geometry.Building.TameDescent.LiftedGroupStability
import Langlands.Geometry.Building.TameDescent.LiftedCompatibility
import Langlands.Geometry.Building.UnramifiedDepth.Finite.ChartTranslation
import Langlands.GroupScheme.IntegralModel.UnramifiedTorusFiniteSplitting
import Langlands.GaloisCohomology.Local.Arithmetic.SeparableClosure

/-! # Galois invariance of the translated filtration in an apartment lift -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois Langlands.LocalGalois.Separable Langlands.LocalField
open Langlands.GaloisCohomology.Local

namespace Langlands.Geometry.Building
namespace LiftComparison

open DatumTransport

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 100000

section Extension

variable (F l : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field l] [ValuativeRel l] [TopologicalSpace l]
  [IsNonarchimedeanLocalField l] [Algebra F l]

private local instance : NontriviallyNormedField F := localNormedField F
private local instance : IsUltrametricDist F := localNormedField_ultrametric F
private local instance : CompleteSpace F := localNormedField_complete F
private local instance : NontriviallyNormedField l := localNormedField l
private local instance : IsUltrametricDist l := localNormedField_ultrametric l
private local instance : CompleteSpace l := localNormedField_complete l

private theorem invariant_over_base (M : Type u) [Field M]
    [Algebra F M] [Algebra l M] [IsScalarTower F l M]
    [Algebra.IsAlgebraic F M] [Algebra.IsAlgebraic l M]
    (hv : IsValuationExtension F l) (σ : M ≃ₐ[F] M) (x : M) :
    algebraicExtensionAddValuation l M (σ x) = algebraicExtensionAddValuation l M x := by
  let v := spectralValuation F M
  let w := spectralValuation l M
  let : (ValuativeRel.valuation F).HasExtension v :=
    IntegralModel.UnramifiedTorusSplitting.spectralValuation_hasExtension F M
  let : (ValuativeRel.valuation l).HasExtension w :=
    IntegralModel.UnramifiedTorusSplitting.spectralValuation_hasExtension l M
  have h₁ : @ValuativeExtension F M _ _ _ (ValuativeRel.ofValuation v) _ := by
    refine @ValuativeExtension.mk F M _ _ _ (ValuativeRel.ofValuation v) _ (fun a b => ?_)
    change v (algebraMap F M a) ≤ v (algebraMap F M b) ↔ a ≤ᵥ b
    rw [Valuation.HasExtension.val_map_le_iff (ValuativeRel.valuation F),
      (ValuativeRel.valuation F).vle_iff_le]
  have h₂ : @ValuativeExtension F M _ _ _ (ValuativeRel.ofValuation w) _ := by
    refine @ValuativeExtension.mk F M _ _ _ (ValuativeRel.ofValuation w) _ (fun a b => ?_)
    change w (algebraMap F M a) ≤ w (algebraMap F M b) ↔ a ≤ᵥ b
    rw [IsScalarTower.algebraMap_apply F l M a, IsScalarTower.algebraMap_apply F l M b,
      Valuation.HasExtension.val_map_le_iff (ValuativeRel.valuation l),
      ← (ValuativeRel.valuation l).vle_iff_le]
    exact hv a b
  have he : v.IsEquiv w := by
    intro a b
    change (ValuativeRel.ofValuation v).vle a b ↔ (ValuativeRel.ofValuation w).vle a b
    rw [valuativeRel_eq_of_isAlgebraic F h₁ h₂]
  apply logAdditiveValuation_invariant
  intro y
  apply he.eq_iff.mp
  exact NNReal.eq (spectralNorm_eq_of_equiv (K := F) σ y).symm

local notation "L" => inertiaFixedField l
local notation "Ω" => SeparableClosure l

private theorem coefficient_extension [IsGalois F l] [Algebra F (inertiaFixedField l)]
    [IsScalarTower F l (inertiaFixedField l)] (hv : IsValuationExtension F l) (σ : L ≃ₐ[F] L) :
    ∃ τ : Ω ≃+* Ω, (algebraMap L Ω).comp σ.toRingEquiv.toRingHom =
        τ.toRingHom.comp (algebraMap L Ω) ∧
      ∀ z, algebraicExtensionAddValuation l Ω (τ z) = algebraicExtensionAddValuation l Ω z := by
  let : Algebra F Ω := Algebra.compHom Ω (algebraMap F l)
  let : IsScalarTower F l Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : IsScalarTower F L Ω := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply F l L, ← IsScalarTower.algebraMap_apply l L Ω]
    rfl
  let : IsSepClosure F Ω := ⟨IsSepClosure.sep_closed l, Algebra.IsSeparable.trans F l Ω⟩
  refine ⟨(σ.liftNormal Ω).toRingEquiv, ?_, invariant_over_base F l Ω hv (σ.liftNormal Ω)⟩
  exact RingHom.ext fun x => (σ.liftNormal_commutes Ω x).symm

end Extension

private theorem translated_invariance {H : Type*} [Group H] (D : Subgroup H)
    (p : H) (θ : H →* H)
    (he : D.map ((MulAut.conj (p⁻¹ * θ p)).toMonoidHom.comp θ) = D) :
    (D.map (MulAut.conj p).toMonoidHom).map θ = D.map (MulAut.conj p).toMonoidHom := by
  have h := congrArg (fun X : Subgroup H => X.map (MulAut.conj p).toMonoidHom) he
  rw [Subgroup.map_map] at h ⊢
  refine Eq.trans (congrArg (fun f => D.map f) ?_) h
  apply MonoidHom.ext
  intro y
  change θ (p * y * p⁻¹) = p * (p⁻¹ * θ p * θ y * (p⁻¹ * θ p)⁻¹) * p⁻¹
  rw [map_mul, map_mul, map_inv]
  group

section Chart

variable (l : Type u) [Field l] [ValuativeRel l] [TopologicalSpace l]
  [IsNonarchimedeanLocalField l]

local notation "L" => inertiaFixedField l
local notation "Ω" => SeparableClosure l

private theorem chart_stability [Algebra (inertiaFixedField l) (inertiaFixedField l)]
    {H : GroupScheme (Spec (CommRingCat.of L))} [IsAffineHom H.X.hom]
    (B : MaximalUnramified.BuildingData l H) (hT : IsTorus B.centralizer.Z)
    (g : baseChanged L L H ≅ H) (hb : Function.Bijective (algebraMap L L))
    (τ : Ω ≃+* Ω) (he : (algebraMap L Ω).comp (algebraMap L L) =
      τ.toRingHom.comp (algebraMap L Ω))
    (hval : ∀ z, algebraicExtensionAddValuation l Ω (τ z) = algebraicExtensionAddValuation l Ω z)
    {c : rationalPoints H} {a : B.Apartment ≃ᵃ[ℝ] B.Apartment}
    {E : Equiv.Perm B.ReducedBuilding}
    (hE : B.apartment.IsChartIso B.apartment
      ((rationalPoints.map g.hom).comp (rationalExtend L L H)) c a E)
    (p : rationalPoints H) (x : B.Apartment) (hfix : E (p • B.apartmentMap x) =
      p • B.apartmentMap x) (r : ℝ≥0) :
    ((B.minimalCongruentMoyPrasad hT x r).map (MulAut.conj p).toMonoidHom).map
      ((rationalPoints.map g.hom).comp (rationalExtend L L H)) =
      (B.minimalCongruentMoyPrasad hT x r).map (MulAut.conj p).toMonoidHom := by
  let θ := (rationalPoints.map g.hom).comp (rationalExtend L L H)
  let q := p⁻¹ * θ p
  have hxy : q • E (B.apartmentMap x) = B.apartmentMap x := by
    have h₀ := hE.map_smul_apartmentMap 1 x
    rw [one_smul, map_one, one_mul] at h₀
    rw [hE.map_smul_apartmentMap, mul_smul] at hfix
    rw [h₀, show q = p⁻¹ * θ p from rfl, mul_smul, hfix, inv_smul_smul]
  have hm := (B.map_depth_of_translated_chartIso B g hb
    (order_invariant l (RingEquiv.ofBijective (algebraMap L L) hb))
    τ he hval hT hT hE q x x hxy r).1
  apply translated_invariance
  refine Eq.trans (congrArg (fun f => (B.minimalCongruentMoyPrasad hT x r).map f) ?_) hm
  apply MonoidHom.ext
  intro y
  change MulAut.conj q (rationalPoints.map g.hom (rationalExtend L L H y)) =
    rationalPoints.map (g.hom ≫ (H.innerIso q).hom) (rationalExtend L L H y)
  rw [rationalPoints.map_comp_apply, rationalPoints_map_innerIso]
  rfl

private theorem stable_under_act (F : Type u) [Field F] [Algebra F (inertiaFixedField l)]
    (G : GroupScheme (Spec (CommRingCat.of F)))
    {H : GroupScheme (Spec (CommRingCat.of L))} [IsAffineHom H.X.hom]
    (f : H ≅ baseChanged F L G)
    (B : MaximalUnramified.BuildingData l H) (hT : IsTorus B.centralizer.Z)
    (σ : L ≃ₐ[F] L) (τ : Ω ≃+* Ω)
    (he : (algebraMap L Ω).comp σ.toRingEquiv.toRingHom =
      τ.toRingHom.comp (algebraMap L Ω))
    (hval : ∀ z, algebraicExtensionAddValuation l Ω (τ z) = algebraicExtensionAddValuation l Ω z)
    {c : rationalPoints H} {a : B.Apartment ≃ᵃ[ℝ] B.Apartment}
    {E : Equiv.Perm B.ReducedBuilding}
    (hE : B.apartment.IsChartIso B.apartment (act F L G f σ).toMonoidHom c a E)
    (p : rationalPoints H) (x : B.Apartment) (hfix : E (p • B.apartmentMap x) =
      p • B.apartmentMap x) (r : ℝ≥0) :
    ((B.minimalCongruentMoyPrasad hT x r).map (MulAut.conj p).toMonoidHom).map
      (act F L G f σ).toMonoidHom =
      (B.minimalCongruentMoyPrasad hT x r).map (MulAut.conj p).toMonoidHom := by
  let : Algebra L L := σ.toRingEquiv.toRingHom.toAlgebra
  let g : baseChanged L L H ≅ H := (GroupScheme.baseChange (baseMap L L)).mapIso f ≪≫
    galoisDescentIso F L G σ ≪≫ f.symm
  have hg : (rationalPoints.map g.hom).comp (rationalExtend L L H) =
      (act F L G f σ).toMonoidHom := by
    apply MonoidHom.ext
    intro y
    rw [MonoidHom.comp_apply, act_apply]
    rw [show g.hom = (GroupScheme.baseChange (baseMap L L)).map f.hom ≫
      (galoisDescentIso F L G σ).hom ≫ f.inv from rfl, rationalPoints.map_comp_apply,
      rationalPoints.map_comp_apply, ← rationalExtend_map]
    apply congrArg (rationalPoints.map f.inv)
    rw [rationalExtend_hom_eq_baseChangeSectionHom]
    exact IntegralModel.galoisDescentIso_baseChangeBasePoint F L G σ _
  rw [← hg] at hE ⊢
  exact chart_stability l B hT g σ.bijective τ he hval hE p x hfix r

end Chart

private theorem push_invariance {M : Type u} [Field M]
    {H U : GroupScheme (Spec (CommRingCat.of M))} (f : H ≅ U)
    (θ : rationalPoints U →* rationalPoints U) (D : Subgroup (rationalPoints H))
    (p : rationalPoints H)
    (h : (D.map (MulAut.conj p).toMonoidHom).map
        ((rationalPoints.map f.inv).comp (θ.comp (rationalPoints.map f.hom))) =
      D.map (MulAut.conj p).toMonoidHom) :
    (D.map (rationalPoints.map (H.innerIso p ≪≫ f).hom)).map θ =
      D.map (rationalPoints.map (H.innerIso p ≪≫ f).hom) := by
  have h₁ : rationalPoints.map (H.innerIso p ≪≫ f).hom =
      (rationalPoints.map f.hom).comp (MulAut.conj p).toMonoidHom := by
    apply MonoidHom.ext
    intro x
    rw [Iso.trans_hom, rationalPoints.map_comp_apply, rationalPoints_map_innerIso]
    rfl
  have h₂ := congrArg (fun Y => Y.map (rationalPoints.map f.hom)) h
  rw [h₁, ← Subgroup.map_map]
  rw [Subgroup.map_map] at h₂ ⊢
  refine Eq.trans (congrArg (fun φ => (D.map (MulAut.conj p).toMonoidHom).map φ) ?_) h₂
  apply MonoidHom.ext
  intro x
  simp only [MonoidHom.comp_apply, rationalPoints.map_iso_inv_hom]

open private upper_properties from Langlands.Geometry.Building.TameDescent.LiftedCompatibility

section Fixed

variable (F l : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field l] [ValuativeRel l] [TopologicalSpace l]
  [IsNonarchimedeanLocalField l] [Algebra F l] [IsGalois F l]
  [Algebra F (inertiaFixedField l)] [IsScalarTower F l (inertiaFixedField l)]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
  {Q : ParahoricBuildingData (baseChanged F l G)} {t : Q.UnramifiedComparisonTorus}
  (B : t.ApartmentLift)

local notation "L" => inertiaFixedField l
local notation "f" => towerBaseChangeIso F l L G

private theorem fixed_local (hv : IsValuationExtension F l)
    (hQ : Q.apartment.HasCommonApartments)
    (ρ : (l ≃ₐ[F] l) →* Equiv.Perm Q.ReducedBuilding)
    (hρ : ∀ σ, Q.toValuationBuildingData.IsBuildingIso Q.toValuationBuildingData (ρ σ) ∧
      ∀ (g : rationalPoints (baseChanged F l G)) y, ρ σ (g • y) = rationalConjugate F l G σ g • ρ σ y)
    (h : rationalPoints (baseChanged F l G)) (z : Q.Apartment)
    (hfix : ∀ τ, ρ τ (h • Q.apartmentMap z) = h • Q.apartmentMap z)
    (r : ℝ≥0) (σ : L ≃ₐ[F] L) :
    let D := B.buildingData.minimalCongruentMoyPrasad B.centralizer_isTorus (B.e z) r
    let p := rationalExtend l L (baseChanged F l G) h
    (D.map (MulAut.conj p).toMonoidHom).map (act F L G f σ).toMonoidHom =
      D.map (MulAut.conj p).toMonoidHom := by
  intro D p
  obtain ⟨S, hS⟩ := exists_action F L G f B.buildingData (MaximalUnramified.exists_order_eq_one l)
    (fun σ => order_invariant l σ.toRingEquiv)
  have hu := (upper_properties F l G B S hS hQ ρ hρ).2 σ (h • Q.apartmentMap z)
  rw [hfix, B.buildingMap_smul, B.buildingMap_apartmentMap] at hu
  obtain ⟨τ, he, hval⟩ := coefficient_extension F l hv σ
  obtain ⟨c, a, hE⟩ := hS σ
  exact stable_under_act l F G f B.buildingData B.centralizer_isTorus σ τ he hval hE p (B.e z) hu r

end Fixed

end LiftComparison

open LiftComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 100000

theorem liftedGroupStability : LiftedGroupStabilityStatement.{u} := by
  intro 𝔅 h𝔅 F _ _ _ _ l _ _ _ _ _ _ _ hv K L _ _ _ _ G _ hG ρ hρ Q t B h z hfix r N σ
  have hQ := (h𝔅 l (baseChanged F l G) Q.isConnectedReductive).groupAxioms
  have hcQ : Q.apartment.HasCommonApartments := hQ.building.hasCommonApartments _
  have hh := fixed_local F l G B hv hcQ ρ hρ h z hfix r (σ.restrictScalars F)
  dsimp only at hh
  rw [act_over F K L G (towerBaseChangeIso F l L G) σ] at hh
  exact push_invariance (towerBaseChangeIso F l L G ≪≫ (towerBaseChangeIso F K L G).symm)
    (rationalConjugate K L (baseChanged F K G) σ).toMonoidHom
    (B.buildingData.minimalCongruentMoyPrasad B.centralizer_isTorus (B.e z) r)
    (rationalExtend l L (baseChanged F l G) h) hh

end Langlands.Geometry.Building
