import Langlands.Geometry.Building.TameDescent.TameLiftedEmbedding
import Langlands.Geometry.Building.TameDescent.IntegerBuildingChartRigidity
import Langlands.Geometry.Building.TameDescent.FixedPointEmbeddingProperties
import Langlands.Geometry.Building.UnramifiedDepth.Finite.LiftFixedBuilding
import Langlands.Geometry.Building.KPRootGroupLiftIndependence
import Langlands.Geometry.Building.UnramifiedDescentAffineApartment
import Langlands.Geometry.Building.ValuationAffineRootSystems
import Langlands.Geometry.Building.ValuationBuildingQuotientComparison
import Langlands.Geometry.Building.FullValidity.DatumTransport.Base
import Langlands.Geometry.Building.MaximalUnramifiedUniformizer

/-! # Rigidity of affine maps into an integer-valued building -/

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

section Rigidity

open Langlands.GroupScheme.RealTorusSpace

variable {k K M : Type u} [Field k] [Field K] [Field M]
  {S : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {i : S.toGrp ⟶ G} [Mono i.hom.hom.left] {ω : kˣ → ℝ}
  {T : CommGroupScheme (Spec (CommRingCat.of K))}
  {H : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom H.X.hom]
  {j : T.toGrp ⟶ H} [Mono j.hom.hom.left] {ω' : Kˣ → ℝ}
  {U : CommGroupScheme (Spec (CommRingCat.of M))}
  {J : GroupScheme (Spec (CommRingCat.of M))} [IsAffineHom J.X.hom]
  {r : U.toGrp ⟶ J} [Mono r.hom.hom.left] {ω'' : Mˣ → ℝ}

def MapsCharts (D : KPApartmentData i ω) (E : KPApartmentData j ω')
    (u : D.ReducedBuilding → E.ReducedBuilding) : Prop :=
  ∀ g : rationalPoints G, ∃ (h : rationalPoints H) (a : D.Apartment →ᵃ[ℝ] E.Apartment),
    ∀ x, u (g • D.apartmentMap x) = h • E.apartmentMap (a x)

variable {D : KPApartmentData i ω} {E : KPApartmentData j ω'} {C : KPApartmentData r ω''}

theorem MapsCharts.comp {u : D.ReducedBuilding → E.ReducedBuilding}
    {v : E.ReducedBuilding → C.ReducedBuilding}
    (hv : MapsCharts E C v) (hu : MapsCharts D E u) : MapsCharts D C (v ∘ u) := by
  intro g
  obtain ⟨h, a, ha⟩ := hu g
  obtain ⟨q, b, hb⟩ := hv h
  exact ⟨q, b.comp a, fun x => (congrArg v (ha x)).trans (hb _)⟩

theorem mapsCharts_of_iso {θ : rationalPoints G →* rationalPoints H}
    {c : rationalPoints H} {a : D.Apartment ≃ᵃ[ℝ] E.Apartment}
    {Φ : D.ReducedBuilding ≃ E.ReducedBuilding} (h : D.IsChartIso E θ c a Φ) :
    MapsCharts D E Φ :=
  fun g => ⟨θ g * c, a.toAffineMap, h.map_smul_apartmentMap g⟩

theorem unique (D : KPApartmentData i ω) (hG : IsConnectedReductive G)
    (hi : IsMaximalSplitTorus i) (hcommon : D.HasCommonApartments)
    (hr : AffineRootSystem.IsAffineRootSystemWithRankZero D.affineRoots)
    {w : Valuation K (WithZero (Multiplicative ℤ))} (B : IntegerValuationBuildingData w H)
    (hw : ∃ t : Kˣ, IntegerValuation.order w t = 1)
    (θ : rationalPoints G → rationalPoints H)
    {u v : D.ReducedBuilding → B.ReducedBuilding}
    (hu : ∀ g y, u (g • y) = θ g • u y) (hv : ∀ g y, v (g • y) = θ g • v y)
    (hinj : Function.Injective v) (hrange : Set.range u ⊆ Set.range v)
    (ha : MapsCharts D B.apartment u) (hb : MapsCharts D B.apartment v) :
    ∀ y, u y = v y := by
  classical
  have hvertex (x : D.Apartment) (hx : AffineRootSystem.IsVertex D.affineRoots x) :
      u (D.apartmentMap x) = v (D.apartmentMap x) := by
    obtain ⟨z, hz⟩ := hrange (Set.mem_range_self (D.apartmentMap x))
    have he : z = D.apartmentMap x := by
      apply D.eq_of_vertex_of_fixed_by_sharpFixer_of_commonApartments hG hi hcommon hx
      intro g hg
      apply hinj
      rw [hv, hz, ← hu, D.mem_reducedFixer.mp (D.sharpFixer_le_reducedFixer x hg)]
    exact hz.symm.trans (congrArg v he)
  have hB := B.hasCommonApartments hw
  have seg {m : D.ReducedBuilding → B.ReducedBuilding} (hm : MapsCharts D B.apartment m)
      (x y : D.Apartment) (t : Set.Icc (0 : ℝ) 1) :
      m (D.apartmentMap (AffineMap.lineMap x y (t : ℝ))) =
        B.apartment.chosenSegmentPoint hB (m (D.apartmentMap x)) (m (D.apartmentMap y)) t := by
    obtain ⟨p, a, hp⟩ := hm 1
    simp only [one_smul] at hp
    rw [hp, hp x, hp y, a.apply_lineMap,
      B.apartment.chosenSegmentPoint_smul_apartmentMap B.isConnectedReductive
        B.isMaximalSplitTorus hB]
  let : Smooth G.X.hom := hG.smooth
  let : Fintype (relativeRoots i) := (hi.1.1.finite_relativeRoots i).fintype
  let := RootTranslationMetric.normedAddCommGroup i
  let := RootTranslationMetric.normedSpace i
  let := RootTranslationMetric.finiteDimensional i
  intro y
  obtain ⟨g, x, rfl⟩ := D.exists_smul_apartmentMap y
  rw [hu, hv]
  apply congrArg (fun z => θ g • z)
  refine AffineRootSystem.forall_of_isVertex_of_lineMap hr
    (fun z => u (D.apartmentMap z) = v (D.apartmentMap z)) hvertex ?_ x
  intro z w hz hw t ht ht'
  rw [seg ha z w ⟨t, ht, ht'⟩, seg hb z w ⟨t, ht, ht'⟩, hz, hw]

end Rigidity

section Lifts

open UnramifiedBuildingDescent

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] {P : ParahoricBuildingData G} {t : P.UnramifiedComparisonTorus}
  (A : t.ApartmentLift)

theorem mapsCharts_lift :
    MapsCharts P.apartment A.buildingData.apartment A.buildingMap := by
  let : Smooth G.X.hom := P.isConnectedReductive.smooth
  let B := P.toValuationBuildingData
  let res := apartmentRestriction t.isMaximalSplitTorus A.oppositeFactorPairs A.apartment B t.f
  obtain ⟨hinj, hsurj⟩ := A.restrict_injective_and_surjective
  have hcar (ψ : RootFunctionFamily B.S G) :
      ψ ∈ B.apartment.carrier ↔
        ∃ x : A.apartment.Apartment, apartmentGaloisFixed A.apartment x ∧ ψ = res x := by
    constructor
    · intro hψ
      let w : P.Apartment := ⟨ψ, hψ⟩
      exact ⟨A.e w, A.fixed w, A.restrict w⟩
    · rintro ⟨x, hx, rfl⟩
      exact hsurj x hx
  let a := descentAffineMap t.isMaximalSplitTorus A.oppositeFactorPairs A.apartment B t.f hcar hinj
  have ha (x : P.Apartment) : a x = A.e x :=
    descentPoint_eq B (apartmentGaloisFixed A.apartment) res hcar hinj (A.fixed x) x (A.restrict x)
  intro g
  refine ⟨rationalExtend F (inertiaFixedField F) G g, a, fun x => ?_⟩
  rw [A.buildingMap_smul, ha]
  exact congrArg (fun y => rationalExtend F (inertiaFixedField F) G g • y)
    (A.buildingMap_apartmentMap x)

local notation "K" => inertiaFixedField F

theorem lift_action :
    ∃ R : (K ≃ₐ[F] K) → Equiv.Perm A.buildingData.ReducedBuilding,
      Set.range A.buildingMap = {y | ∀ σ, R σ y = y} ∧
      ∀ σ, ∃ (c : rationalPoints (baseChanged F K G))
        (a : A.buildingData.Apartment ≃ᵃ[ℝ] A.buildingData.Apartment),
        A.buildingData.apartment.IsChartIso A.buildingData.apartment
          (rationalConjugate F K G σ).toMonoidHom c a (R σ) := by
  classical
  let x : P.Apartment := Classical.arbitrary _
  exact ⟨_, A.range_buildingMap_eq_galoisFixed x,
    fun σ => ⟨_, _, A.isChartIso_galoisQuotientAction x σ⟩⟩

theorem lift_range (R : (K ≃ₐ[F] K) → Equiv.Perm A.buildingData.ReducedBuilding)
    (hR : ∀ σ, ∃ (c : rationalPoints (baseChanged F K G))
        (a : A.buildingData.Apartment ≃ᵃ[ℝ] A.buildingData.Apartment),
        A.buildingData.apartment.IsChartIso A.buildingData.apartment
          (rationalConjugate F K G σ).toMonoidHom c a (R σ)) :
    Set.range A.buildingMap = {y | ∀ σ, R σ y = y} := by
  obtain ⟨Q, hr, hQ⟩ := lift_action A
  have he : R = Q := by
    funext σ
    obtain ⟨_, _, h₁⟩ := hR σ
    obtain ⟨_, _, h₂⟩ := hQ σ
    have hv := MaximalUnramified.exists_order_eq_one F
    exact IntegerValuationBuildingData.chartIso_eq (B := A.buildingData) (C := A.buildingData)
      hv hv (rationalConjugate F K G σ).surjective h₁ h₂
  rw [he, hr]

end Lifts

end LiftComparison
end Langlands.Geometry.Building
