import Langlands.Geometry.Building.IsomorphismCompatibilityFieldExtension
import Langlands.Geometry.Building.IntegerOmegaApartmentUniqueness
import Langlands.Geometry.Building.IntegerValuationBuildingBasedTransport
import Langlands.Geometry.Building.NormalizerPointsRingEquiv
import Langlands.GroupScheme.Rational.MaximalSplitTorusFieldIso
import Langlands.GroupScheme.Rational.ParabolicPointConjugation

/-! # Chart comparison across an integer-valued field isomorphism -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 250000

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.GroupScheme.RealTorusSpace

namespace Langlands.Geometry.Building.IntegerValuationBuildingData

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {H : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom H.X.hom]
  {v : Valuation k (WithZero (Multiplicative ℤ))} {w : Valuation K (WithZero (Multiplicative ℤ))}
  (B : IntegerValuationBuildingData v G) (C : IntegerValuationBuildingData w H)

local notation "b" => algebraBaseMap k K
local notation "S_K" =>
  CategoryTheory.Functor.obj (CommGroupScheme.baseChange b) B.S
local notation "i_K" =>
  CategoryTheory.Functor.map (GroupScheme.baseChange b) B.i

/-- The normalized integer-valued version of comparison across an isomorphism of
fields, with a specified isomorphism of the two maximal split tori. -/
theorem exists_basedChartIso_of_fieldIso
    (f : baseChanged k K G ≅ H) (s : S_K ≅ C.S)
    (hs : i_K ≫ f.hom = CommGroupScheme.groupHom s.hom ≫ C.i)
    (hbij : Function.Bijective (algebraMap k K))
    (horder : ∀ t : kˣ, IntegerValuation.order w
      (Units.map (algebraMap k K).toMonoidHom t) = IntegerValuation.order v t)
    (hν : ∃ t : kˣ, IntegerValuation.order v t ≠ 0)
    (hmax : IsMaximalSplitTorus (T := S_K) i_K) :
    ∃ (a : B.Apartment ≃ᵃ[ℝ] C.Apartment) (E : B.ReducedBuilding ≃ C.ReducedBuilding),
      B.apartment.IsChartIso C.apartment
        ((rationalPoints.map f.hom).comp (rationalExtend k K G)) 1 a E := by
  have : Smooth G.X.hom := B.isConnectedReductive.smooth
  have : IsAffineHom (baseChanged k K G).X.hom := by
    change IsAffineHom (Limits.pullback.snd G.X.hom b)
    infer_instance
  have : Mono (i_K).hom.hom.left := mono_of_isMaximalSplitTorus hmax
  have hS : IsSplitTorus B.S.toGrp := B.isMaximalSplitTorus.1.1
  have hE : RelativeRoot.HasOppositeFactorPairs B.i := by
    have h := rootRankOneFactorization.{u} k G B.isConnectedReductive B.S B.i B.isMaximalSplitTorus
    exact fun a ha x hx hx1 => (h a ha x hx hx1).1.exists
  let D := C.apartment.transport s.symm f.symm (torusTransport_inverse_square s f hs)
  let Z := B.centralizer.baseChangeOfBasedIso C.centralizer s f hs
  have hD : IntegerValuation.IsOmegaCompatible w D Z :=
    C.isOmegaCompatible.transport_basedIso w C.centralizer Z s.symm f.symm
      (torusTransport_inverse_square s f hs)
  let R := IntegerValuation.fieldRestrictApartment hS v w horder B.i hE hν D
  have hR : IntegerValuation.IsOmegaCompatible v R B.centralizer :=
    IntegerValuation.fieldRestrictApartment_isOmegaCompatible hS v w horder B.i hE hν D
      B.centralizer Z.bijective hD
  have hEq : R = B.apartment :=
    integerOmegaCompatibleApartmentUniqueness.{u} k v G B.isConnectedReductive B.S B.i
      B.isMaximalSplitTorus B.centralizer R B.apartment hR B.isOmegaCompatible
  let ω : Kˣ →* Multiplicative ℝ :=
    (Int.castAddHom ℝ).toMultiplicative.comp (IntegerValuation.orderUnits w)
  have hω : ∃ t : kˣ, (ω (Units.map (algebraMap k K).toMonoidHom t)).toAdd ≠ 0 := by
    obtain ⟨t, ht⟩ := hν
    exact ⟨t, by change IntegerValuation.order w _ ≠ 0; rw [horder]; exact ht⟩
  have hω' : (fun t : kˣ => (ω (Units.map (algebraMap k K).toMonoidHom t)).toAdd) =
      IntegerValuation.order v := funext horder
  let P := KPApartmentData.fieldRestrict B.i hS hE ω hω D
  have hRP : R = P.reindexOrder hω' :=
    KPApartmentData.ext (by rw [KPApartmentData.reindexOrder_carrier]; rfl)
  obtain ⟨a₀, E₀, h₀⟩ := KPApartmentData.exists_isChartIso_of_eq (hEq.symm.trans hRP)
  obtain ⟨a₁, E₁, h₁⟩ := KPApartmentData.exists_isChartIso_of_eq
    (KPApartmentData.reindexOrder_symm P hω')
  have h₂ := KPApartmentData.isChartIso_reindexOrder (P.reindexOrder hω') hω'.symm
  have hθ := rationalExtend_bijective_of_bijective k K G hbij
  have h₃ := KPApartmentData.isChartIso_fieldRestrictBuildingEquiv B.i hS hE ω hω hθ
    (mem_normalizerPoints_rationalExtend_iff (K := K) B.i) D
  obtain ⟨a₄, E₄, h₄⟩ := KPApartmentData.exists_isChartIso_transport_symm s f hs C.apartment
  have hc := h₀.trans (h₂.trans (h₁.trans (h₃.trans h₄)))
  simp only [MonoidHom.comp_id, map_one, mul_one] at hc
  exact ⟨_, _, hc⟩

/-- A valued-field isomorphism and an isomorphism of the scalar-extended group
identify the two reduced buildings with their affine-root charts. The translating point
also conjugates the transported torus to the torus of the target chart. -/
theorem exists_chartIso_of_fieldIso
    (f : baseChanged k K G ≅ H)
    (hbij : Function.Bijective (algebraMap k K))
    (horder : ∀ t : kˣ, IntegerValuation.order w
      (Units.map (algebraMap k K).toMonoidHom t) = IntegerValuation.order v t)
    (hν : ∃ t : kˣ, IntegerValuation.order v t ≠ 0) :
    ∃ (c : rationalPoints H) (s : S_K ≅ C.S)
      (a : B.Apartment ≃ᵃ[ℝ] C.Apartment) (E : B.ReducedBuilding ≃ C.ReducedBuilding),
      i_K ≫ f.hom = CommGroupScheme.groupHom s.hom ≫ C.i ≫ (H.innerIso c).hom ∧
      B.apartment.IsChartIso C.apartment
        ((rationalPoints.map f.hom).comp (rationalExtend k K G)) c a E := by
  have hmax : IsMaximalSplitTorus (T := S_K) i_K :=
    B.isMaximalSplitTorus.baseChange_fieldIso (RingEquiv.ofBijective (algebraMap k K) hbij)
  obtain ⟨g, e, he⟩ := (maximalSplitTorusConjugacy.{u} K H C.isConnectedReductive).1
    S_K C.S (i_K ≫ f.hom) C.i (hmax.comp_iso f) C.isMaximalSplitTorus
  let s := CommGroupScheme.isoOfGroupIso e
  let f' := f ≪≫ H.innerIso g
  have hs : i_K ≫ f'.hom = CommGroupScheme.groupHom s.hom ≫ C.i := by
    rw [Iso.trans_hom, ← Category.assoc]
    exact he
  obtain ⟨a, E, hE⟩ := B.exists_basedChartIso_of_fieldIso C f' s hs hbij horder hν hmax
  refine ⟨g⁻¹, s, a, E.trans (MulAction.toPerm g⁻¹), ?_, ?_⟩
  · have hComp : (H.innerIso g).hom ≫ (H.innerIso g⁻¹).hom = 𝟙 H := by
      rw [H.innerIso_inv_hom]
      exact (H.innerIso g).hom_inv_id
    rw [← Category.assoc, ← hs, Iso.trans_hom, Category.assoc, Category.assoc,
      hComp, Category.comp_id]
  · refine ⟨fun p x => ?_, hE.transportedRoots_eq⟩
    rw [Equiv.trans_apply, hE.map_smul_apartmentMap, MonoidHom.comp_apply, mul_one,
      MulAction.toPerm_apply, ← mul_smul]
    congr 1
    rw [Iso.trans_hom, rationalPoints.map_comp_apply, rationalPoints_map_innerIso,
      MulEquiv.coe_toMonoidHom, MulAut.conj_apply, ← mul_assoc, inv_mul_cancel_left,
      MonoidHom.comp_apply]

end Langlands.Geometry.Building.IntegerValuationBuildingData
