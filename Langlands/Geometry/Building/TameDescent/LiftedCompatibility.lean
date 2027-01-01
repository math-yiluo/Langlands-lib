import Langlands.Geometry.Building.TameDescent.LiftedFieldAction
import Langlands.Geometry.Building.TameDescent.LiftedMapRigidity

/-! # Identifying the two lifts of a local building point -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building
namespace LiftComparison

open DatumTransport

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 100000

section Restriction

variable (F E L : Type u) [Field F] [Field E] [Field L]
  [Algebra F E] [Algebra E L] [Algebra F L] [IsScalarTower F E L] [Normal F E]

private theorem stable {Y : Type*} (S : (L ≃ₐ[F] L) →* Equiv.Perm Y)
    (σ : L ≃ₐ[F] L) (y : Y) (hy : ∀ τ : L ≃ₐ[E] L, S (τ.restrictScalars F) y = y)
    (τ : L ≃ₐ[E] L) : S (τ.restrictScalars F) (S σ y) = S σ y := by
  let u := σ⁻¹ * τ.restrictScalars F * σ
  have hu (a : E) : u (algebraMap E L a) = algebraMap E L a := by
    change σ.symm (τ (σ (algebraMap E L a))) = _
    rw [← σ.restrictNormal_commutes E, τ.commutes, σ.restrictNormal_commutes,
      AlgEquiv.symm_apply_apply]
  let ν := AlgEquiv.ofRingEquiv (f := u.toRingEquiv) hu
  have hν : ν.restrictScalars F = σ⁻¹ * τ.restrictScalars F * σ := AlgEquiv.ext fun _ => rfl
  calc
    _ = S σ (S (ν.restrictScalars F) y) := by
      simp only [← Equiv.Perm.mul_apply, ← map_mul, hν, mul_assoc, mul_inv_cancel_left]
    _ = _ := by rw [hy ν]

variable (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
  {H : GroupScheme (Spec (CommRingCat.of L))} [IsAffineHom H.X.hom]
  (f : H ≅ baseChanged F L G)
  {w : Valuation L (WithZero (Multiplicative ℤ))}
  (B : IntegerValuationBuildingData w H)
  (S : (L ≃ₐ[F] L) →* Equiv.Perm B.ReducedBuilding)

private theorem intertwines
    (hw : ∃ t : Lˣ, IntegerValuation.order w t = 1)
    (hS : ∀ σ, ∃ (c : rationalPoints H) (a : B.Apartment ≃ᵃ[ℝ] B.Apartment),
      B.apartment.IsChartIso B.apartment (act F L G f σ).toMonoidHom c a (S σ))
    {T : CommGroupScheme (Spec (CommRingCat.of E))}
    {i : T.toGrp ⟶ baseChanged F E G} [Mono i.hom.hom.left] {ω : Eˣ → ℝ}
    (D : KPApartmentData i ω) (hG : IsConnectedReductive (baseChanged F E G))
    (hi : IsMaximalSplitTorus i) (hcommon : D.HasCommonApartments)
    (hr : AffineRootSystem.IsAffineRootSystemWithRankZero D.affineRoots)
    (J : D.ReducedBuilding → B.ReducedBuilding) (hinj : Function.Injective J)
    (hJ : ∀ g y, J (g • y) =
      rationalPoints.map f.inv (relativeRationalExtend F E L G g) • J y)
    (hfixed : Set.range J = {y | ∀ τ : L ≃ₐ[E] L, S (τ.restrictScalars F) y = y})
    (ha : MapsCharts D B.apartment J)
    (σ : L ≃ₐ[F] L) (R : Equiv.Perm D.ReducedBuilding)
    (hR : ∀ (g : rationalPoints (baseChanged F E G)) y,
      R (g • y) = rationalConjugate F E G (σ.restrictNormal E) g • R y)
    (hb : MapsCharts D D R) :
    ∀ y, S σ (J y) = J (R y) := by
  obtain ⟨c, a, hs⟩ := hS σ
  refine unique D hG hi hcommon hr B hw
    (fun g => rationalPoints.map f.inv (relativeRationalExtend F E L G
      (rationalConjugate F E G (σ.restrictNormal E) g)))
    (u := S σ ∘ J) (v := J ∘ R) ?_ ?_ (hinj.comp R.injective) ?_
      ((mapsCharts_of_iso hs).comp ha) (ha.comp hb)
  · intro g y
    simp only [Function.comp_apply, hJ, hs.smul_apply, relativeRationalExtend_rationalConjugate,
      act_apply, rationalPoints.map_iso_inv_hom]
  · intro g y
    simp only [Function.comp_apply, hR, hJ]
  · have he : Set.range (J ∘ R) = Set.range J := R.surjective.range_comp J
    rw [he, hfixed]
    rintro _ ⟨y, rfl⟩
    have hy : J y ∈ Set.range J := Set.mem_range_self y
    rw [hfixed] at hy
    exact stable F E L S σ (J y) hy

end Restriction

section LowerLift

variable (F L : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field L] [Algebra F L]
  [Algebra (inertiaFixedField F) L] [IsScalarTower F (inertiaFixedField F) L]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
  {H : GroupScheme (Spec (CommRingCat.of L))} [IsAffineHom H.X.hom]
  (f : H ≅ baseChanged F L G)
  {w : Valuation L (WithZero (Multiplicative ℤ))}
  (B : IntegerValuationBuildingData w H)
  (S : (L ≃ₐ[F] L) →* Equiv.Perm B.ReducedBuilding)
  {P : ParahoricBuildingData G} {t : P.UnramifiedComparisonTorus}
  (A : t.ApartmentLift)

local notation "K" => inertiaFixedField F

set_option maxHeartbeats 420000 in
theorem lower_fixed
    (hw : ∃ t : Lˣ, IntegerValuation.order w t = 1)
    (hS : ∀ σ, ∃ (c : rationalPoints H) (a : B.Apartment ≃ᵃ[ℝ] B.Apartment),
      B.apartment.IsChartIso B.apartment (act F L G f σ).toMonoidHom c a (S σ))
    (J : A.buildingData.ReducedBuilding → B.ReducedBuilding) (hinj : Function.Injective J)
    (hJ : ∀ g y, J (g • y) =
      rationalPoints.map f.inv (relativeRationalExtend F K L G g) • J y)
    (hfixed : Set.range J = {y | ∀ τ : L ≃ₐ[K] L, S (τ.restrictScalars F) y = y})
    (ha : MapsCharts A.buildingData.apartment B.apartment J)
    (σ : L ≃ₐ[F] L) (y : P.ReducedBuilding) :
    S σ (J (A.buildingMap y)) = J (A.buildingMap y) := by
  have hv := MaximalUnramified.exists_order_eq_one F
  obtain ⟨R, hRrange, hR⟩ := lift_action A
  obtain ⟨_, _, hc⟩ := hR (σ.restrictNormal K)
  have heq := intertwines F K L G f B S hw hS A.buildingData.apartment
    A.buildingData.isConnectedReductive A.buildingData.isMaximalSplitTorus
    (A.buildingData.hasCommonApartments hv)
    (A.buildingData.isAffineRootSystemWithRankZero_affineRoots hv) J hinj hJ hfixed ha
    σ (R (σ.restrictNormal K)) hc.smul_apply (mapsCharts_of_iso hc)
  have hy : A.buildingMap y ∈ Set.range A.buildingMap := Set.mem_range_self y
  rw [hRrange] at hy
  exact (heq _).trans (congrArg J (hy _))

theorem lower_smul
    (J : A.buildingData.ReducedBuilding → B.ReducedBuilding)
    (hJ : ∀ g y, J (g • y) =
      rationalPoints.map f.inv (relativeRationalExtend F K L G g) • J y)
    (g : rationalPoints G) (y : P.ReducedBuilding) :
    (J ∘ A.buildingMap) (g • y) =
      rationalPoints.map f.inv (rationalExtend F L G g) • (J ∘ A.buildingMap) y := by
  simp only [Function.comp_apply, A.buildingMap_smul, hJ, relativeRationalExtend_extend]

/-- Uniqueness among equivariant maps into the full fixed locus, affine on all charts. -/
def UniqueDescent (P : ParahoricBuildingData G) (m : P.ReducedBuilding → B.ReducedBuilding) : Prop :=
  ∀ (U : (L ≃ₐ[F] L) →* Equiv.Perm B.ReducedBuilding),
      (∀ σ, ∃ (c : rationalPoints H) (a : B.Apartment ≃ᵃ[ℝ] B.Apartment),
        B.apartment.IsChartIso B.apartment (act F L G f σ).toMonoidHom c a (U σ)) →
      ∀ J : P.ReducedBuilding → B.ReducedBuilding,
      (∀ g y, J (g • y) = rationalPoints.map f.inv (rationalExtend F L G g) • J y) →
      (∀ σ y, U σ (J y) = J y) → MapsCharts P.apartment B.apartment J → ∀ y, J y = m y

end LowerLift

section UpperLift

variable (F l : Type u) [Field F] [Field l] [ValuativeRel l] [TopologicalSpace l]
  [IsNonarchimedeanLocalField l] [Algebra F l] [Normal F l]
  [Algebra F (inertiaFixedField l)] [IsScalarTower F l (inertiaFixedField l)]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
  {Q : ParahoricBuildingData (baseChanged F l G)} {t' : Q.UnramifiedComparisonTorus}
  (B : t'.ApartmentLift)

local notation "L" => inertiaFixedField l
local notation "f" => towerBaseChangeIso F l L G

omit [Normal F l] in
private theorem upper_smul (g : rationalPoints (baseChanged F l G)) (y : Q.ReducedBuilding) :
    B.buildingMap (g • y) =
      rationalPoints.map (f).inv (relativeRationalExtend F l L G g) • B.buildingMap y :=
  (B.buildingMap_smul g y).trans
    (congrArg (fun p : rationalPoints (baseChanged l L (baseChanged F l G)) =>
      p • B.buildingMap y) (map_lift F l L G g))

set_option maxHeartbeats 1000000 in
private theorem upper_properties
    (S : (L ≃ₐ[F] L) →* Equiv.Perm B.buildingData.ReducedBuilding)
    (hS : ∀ σ, ∃ (c : rationalPoints (baseChanged l L (baseChanged F l G)))
      (a : B.buildingData.Apartment ≃ᵃ[ℝ] B.buildingData.Apartment),
      B.buildingData.apartment.IsChartIso B.buildingData.apartment
        (act F L G f σ).toMonoidHom c a (S σ))
    (hQ : Q.apartment.HasCommonApartments)
    (ρ : (l ≃ₐ[F] l) →* Equiv.Perm Q.ReducedBuilding)
    (hρ : ∀ σ, Q.toValuationBuildingData.IsBuildingIso Q.toValuationBuildingData (ρ σ) ∧
      ∀ (g : rationalPoints (baseChanged F l G)) y, ρ σ (g • y) = rationalConjugate F l G σ g • ρ σ y) :
    Set.range B.buildingMap = {y | ∀ σ : L ≃ₐ[l] L, S (σ.restrictScalars F) y = y} ∧
    ∀ (σ : L ≃ₐ[F] L) (z : Q.ReducedBuilding),
      S σ (B.buildingMap z) = B.buildingMap (ρ (σ.restrictNormal l) z) := by
  have hw := MaximalUnramified.exists_order_eq_one l
  have hBrange : Set.range B.buildingMap =
      {y | ∀ σ : L ≃ₐ[l] L, S (σ.restrictScalars F) y = y} := by
    refine lift_range B (fun σ => S (σ.restrictScalars F)) ?_
    intro σ
    obtain ⟨c, a, hc⟩ := hS (σ.restrictScalars F)
    rw [act_tower F l L G σ] at hc
    exact ⟨c, a, hc⟩
  refine ⟨hBrange, ?_⟩
  intro σ z
  refine intertwines F l L G f B.buildingData S hw hS Q.apartment Q.isConnectedReductive
    Q.isMaximalSplitTorus hQ
    Q.toValuationBuildingData.isAffineRootSystemWithRankZero_affineRoots
    B.buildingMap B.buildingMap_injective (upper_smul F l G B) hBrange (mapsCharts_lift B)
    σ (ρ (σ.restrictNormal l)) (hρ _).2 ?_ z
  intro g
  obtain ⟨q, a, ha⟩ := (hρ (σ.restrictNormal l)).1.exists_affineEquiv g
  exact ⟨q, a.toAffineMap, ha⟩

omit [Normal F l] in
set_option maxHeartbeats 600000 in
theorem upper_compare [IsGalois F l]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (P : ParahoricBuildingData G) (hP : P.apartment.HasCommonApartments)
    (hQ : Q.apartment.HasCommonApartments)
    (ρ : (l ≃ₐ[F] l) →* Equiv.Perm Q.ReducedBuilding)
    (hρ : ∀ σ, Q.toValuationBuildingData.IsBuildingIso Q.toValuationBuildingData (ρ σ) ∧
      ∀ (g : rationalPoints (baseChanged F l G)) y, ρ σ (g • y) = rationalConjugate F l G σ g • ρ σ y)
    (emb : P.ReducedBuilding → Q.ReducedBuilding) (hinj : Function.Injective emb)
    (he : ∀ (g : rationalPoints G) y, emb (g • y) = rationalExtend F l G g • emb y)
    (hr : Set.range emb = {y | ∀ σ, ρ σ y = y})
    (ha : MapsCharts P.apartment Q.apartment emb) :
    UniqueDescent F L G f B.buildingData P (B.buildingMap ∘ emb) := by
  intro S hS J hJ hfix hJa
  have hw := MaximalUnramified.exists_order_eq_one l
  obtain ⟨hBrange, hcomm⟩ := upper_properties F l G B S hS hQ ρ hρ
  have hB := upper_smul F l G B
  have hsub : Set.range J ⊆ Set.range (B.buildingMap ∘ emb) := by
    rintro _ ⟨y, rfl⟩
    have hm : J y ∈ Set.range B.buildingMap := by
      rw [hBrange]
      exact fun σ => hfix _ _
    obtain ⟨z, hz⟩ := hm
    have hmem : z ∈ Set.range emb := by
      rw [hr]
      intro σ
      obtain ⟨ν, rfl⟩ := lift_aut l F σ
      apply B.buildingMap_injective
      rw [← hcomm, hz, hfix]
    obtain ⟨x, rfl⟩ := hmem
    exact ⟨x, hz⟩
  refine unique P.apartment P.isConnectedReductive P.isMaximalSplitTorus hP
    P.toValuationBuildingData.isAffineRootSystemWithRankZero_affineRoots B.buildingData hw
    (fun g => rationalPoints.map (f).inv (rationalExtend F L G g))
    (u := J) (v := B.buildingMap ∘ emb) hJ ?_
    (B.buildingMap_injective.comp hinj) hsub hJa ((mapsCharts_lift B).comp ha)
  intro g y
  simp only [Function.comp_apply, he, hB, relativeRationalExtend_extend]

end UpperLift

end LiftComparison
end Langlands.Geometry.Building
