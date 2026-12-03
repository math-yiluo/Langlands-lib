import Langlands.BruhatTits.IntegralModels.UnramifiedParahoricModelConstruction
import Langlands.Geometry.Building.IntegerValuationCommonApartmentsProof
import Langlands.Geometry.Building.TameDescent.LocalFixedPointTorusApartment
import Langlands.Geometry.Building.IntegralModelSplitTorusApartment
import Langlands.Geometry.Building.SpecialTorusIntegralModelReduction
import Langlands.Geometry.Building.UnramifiedZeroTransport
import Langlands.Geometry.Building.TorusUnitApartmentFixation
import Langlands.GroupScheme.Rational.MaximalSplitTorusConjugacyProof

/-! # Apartments containing a split torus over the maximal unramified field -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
set_option Elab.async false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable Langlands.BruhatTits.IntegralModels

namespace Langlands.Geometry.Building.MaximalUnramified

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "K" => inertiaFixedField F
local notation "R" => fixedFieldIntegers F
local notation "v" => MaximalUnramified.valuation F

variable {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))}
variable [IsAffineHom H.X.hom] (B : BuildingData F H)
variable {S : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))}

/-- Bounded points of a subgroup of the torus of a translated chart fix that chart. -/
theorem unit_smul_translatedApartmentMap {i : S.toGrp ⟶ H} {g : rationalPoints H}
    {f : S ⟶ B.S} (hf : CommGroupScheme.groupHom f ≫ B.i ≫ (H.innerIso g).hom = i)
    {s : rationalPoints S.toGrp} (hs : s ∈ characterValuationKernel v S.toGrp)
    (x : B.Apartment) : rationalPoints.map i s • B.translatedApartmentMap g x =
      B.translatedApartmentMap g x := by
  have hfix := torusUnitApartmentFixation K v S.toGrp B.S H B.i B.apartment
    B.centralizer B.isOmegaCompatible (CommGroupScheme.groupHom f) s hs x
  rw [← hf, rationalPoints.map_comp_apply, rationalPoints.map_comp_apply,
    rationalPoints_map_innerIso, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  change (g * rationalPoints.map B.i (rationalPoints.map (CommGroupScheme.groupHom f) s) * g⁻¹) •
    g • B.apartmentMap x = g • B.apartmentMap x
  rw [mul_smul, mul_smul, inv_smul_smul, ← rationalPoints.map_comp_apply, hfix]

/-- Every split subtorus is carried by a translate of the reference chart. -/
theorem exists_translatedApartment_torusFactor (i : S.toGrp ⟶ H) (hi : IsSplitSubtorus i) :
    ∃ (g : rationalPoints H) (f : S ⟶ B.S),
      CommGroupScheme.groupHom f ≫ B.i ≫ (H.innerIso g).hom = i := by
  let : Smooth H.X.hom := B.isConnectedReductive.smooth
  let : ConnectedSpace H.X.left := B.isConnectedReductive.connectedSpace
  obtain ⟨T, j, hj, a, ha⟩ := exists_maximalSplitTorus_extension H i hi
  obtain ⟨g, e, he⟩ := smoothMaximalSplitTorusConjugacy K H B.S T B.i j B.isMaximalSplitTorus hj
  refine ⟨g, Additive.ofMul a ≫ (CommGroupScheme.isoOfGroupIso e).inv, ?_⟩
  change (a ≫ e.inv) ≫ B.i ≫ (H.innerIso g).hom = i
  rw [Category.assoc, he, Iso.inv_hom_id_assoc, ha]

private local instance : IsDiscreteValuationRing R :=
  fixedFieldIntegersIsDVR_of_valuesFromBase F (fixedFieldValuesFromBase F)
private local instance : HenselianLocalRing R := fixedFieldIntegersIsHenselian F
private local instance : IsAlgClosed (IsLocalRing.ResidueField R) :=
  (fixedFieldResidueIsAlgClosure F).isAlgClosed
private local instance : Infinite (IsLocalRing.ResidueField R) :=
  SpecialTorusIntegralModel.infinite_residueField_fixedFieldIntegers F

omit [IsAffineHom H.X.hom] in
/-- A split subtorus whose bounded points are integral in the full model has a
closed split extension inside the neutral model. -/
private theorem exists_neutral_splitTorus
    (N : RelativeComponentModelData R K H) (i : S.toGrp ⟶ H) (hi : IsSplitSubtorus i)
    (hb : (characterValuationKernel v S.toGrp).map (rationalPoints.map i) ≤ N.full.integralPoints) :
    ∃ (T : CommGroupScheme (Spec (CommRingCat.of R))) (j : T.toGrp ⟶ N.neutral.group)
      (e : (CommGroupScheme.baseChange (Spec.algebraMap R K)).obj T ≅ S),
      IsSplitTorus T.toGrp ∧ IsClosedSubgroup j ∧
        N.neutral.genericTorusMap T j = CommGroupScheme.groupHom e.hom ≫ i := by
  obtain ⟨T, j, e, hT, hj, he⟩ :=
    IntegralModel.SplitTorusClosure.exists_isSplitTorus_genericTorusMap_eq_of_bounded
      N.full v (SpecialTorusIntegralModel.valuation_units_eq_one F) i hi.1 hi.2 hb
  let : GeometricallyConnected T.toGrp.X.hom := hT.isReductive.geometricallyConnected
  let j' := RelativeIdentityComponent.factor j N.isRelativeComponent
  have hcomp : j' ≫ N.inclusion.hom = j :=
    RelativeIdentityComponent.factor_comp j N.isRelativeComponent
  refine ⟨T, j', e, hT, N.isRelativeComponent.isClosedSubgroup_of_comp (hcomp ▸ hj), ?_⟩
  rw [← he]
  unfold IntegralModel.genericTorusMap
  have h := N.inclusion.generic_comm
  rw [Category.comp_id] at h
  rw [← h, ← Category.assoc, ← Functor.map_comp, hcomp]

/-- A bounded subset of a translated apartment fixed by the unit points of a split
subtorus lies in a translated apartment whose maximal split torus contains that subtorus,
with the same coordinates on the subset. -/
def UnitFixedSplitApartmentStatement : Prop :=
  ∀ (i : S.toGrp ⟶ H), IsSplitSubtorus i →
    ∀ (g : rationalPoints H) (Ω : Set B.Apartment), Ω.Nonempty →
      (∀ l : B.Apartment →ᵃ[ℝ] ℝ, BddAbove (l '' Ω)) →
      (∀ x ∈ Ω, ∀ s ∈ characterValuationKernel v S.toGrp,
        rationalPoints.map i s • B.translatedApartmentMap g x = B.translatedApartmentMap g x) →
      ∃ (h : rationalPoints H) (f : S ⟶ B.S),
        CommGroupScheme.groupHom f ≫ B.i ≫ (H.innerIso h).hom = i ∧
        ∀ x ∈ Ω, B.translatedApartmentMap h x = B.translatedApartmentMap g x

set_option maxHeartbeats 2400000 in
/-- Compare the two split tori in the neutral integral model of the subset. -/
theorem exists_translatedApartment_of_unitFixed : UnitFixedSplitApartmentStatement B (S := S) := by
  intro i hi g Ω hne hb hfix
  obtain ⟨N, hN⟩ := exists_relativeComponentModelData_of_vertexInputs
    vertexOneStabilizerMaximalBounded finiteVertexFixerApproximation maximalBoundedIntegralModel
    IntegralModel.smoothIntersection IntegralModel.finiteIndexEnlargement F H B g Ω hne hb
  change N.full.integralPoints = characterValuationKernel v H ⊓
    B.pointwiseFixer (B.translatedApartmentMap g '' Ω) at hN
  have hbound {T : CommGroupScheme (Spec (CommRingCat.of K))} (j : T.toGrp ⟶ H)
      (hj : ∀ x ∈ Ω, ∀ s ∈ characterValuationKernel v T.toGrp,
        rationalPoints.map j s • B.translatedApartmentMap g x = B.translatedApartmentMap g x) :
      (characterValuationKernel v T.toGrp).map (rationalPoints.map j) ≤ N.full.integralPoints := by
    rw [hN]
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨IntegerValuation.map_mem_characterValuationKernel v j hs, ?_⟩
    apply B.apartment.mem_pointwiseFixer.mpr
    rintro _ ⟨x, hx, rfl⟩
    exact hj x hx s hs
  let iT := B.i ≫ (H.innerIso g).hom
  have hiT := B.isMaximalSplitTorus.comp_iso (H.innerIso g)
  obtain ⟨U, s, eS, hU, hs, heS⟩ := exists_neutral_splitTorus N i hi (hbound i hfix)
  obtain ⟨T, t, eT, hT, ht, heT⟩ := exists_neutral_splitTorus N iT hiT.isSplitSubtorus
    (hbound iT fun x _ a ha => unit_smul_translatedApartmentMap B
      (f := 𝟙 B.S) (by change 𝟙 B.S.toGrp ≫ _ = _; simp [iT]) ha x)
  let : Smooth N.neutral.group.X.hom := N.neutral_smooth
  let : ConnectedSpace N.neutral.specialFibre.X.left :=
    N.neutral.hasConnectedSpecialFibre_of_hasConnectedFibres N.neutral_connectedFibres
  let eT' : ((CommGroupScheme.baseChange (Spec.algebraMap R K)).obj T).toGrp ≅ B.S.toGrp :=
    { hom := CommGroupScheme.groupHom eT.hom
      inv := CommGroupScheme.groupHom eT.inv
      hom_inv_id := congrArg CommGroupScheme.groupHom eT.hom_inv_id
      inv_hom_id := congrArg CommGroupScheme.groupHom eT.inv_hom_id }
  have hmax : IsMaximalSplitTorus (N.neutral.genericTorusMap T t) := by
    rw [heT]
    exact hiT.iso_comp eT'
  have hres := N.neutral.isMaximalTorus_specialFibre_of_generic B.isConnectedReductive hT ht hmax
  obtain ⟨k, hk, f, hf⟩ := N.neutral.exists_integralPoint_subtorus_factor
    N.neutral_smooth s t hs hU hT
    (hres.isMaximalSplitTorus (hT.baseChange (IntegralModel.residueBaseMap R)))
  refine ⟨k * g, eS.inv ≫ f ≫ eT.hom, ?_, ?_⟩
  · change CommGroupScheme.groupHom eS.inv ≫ CommGroupScheme.groupHom f ≫
      CommGroupScheme.groupHom eT.hom ≫ B.i ≫ (H.innerIso (k * g)).hom = i
    change CommGroupScheme.groupHom f ≫ N.neutral.genericTorusMap T t ≫
      (H.innerIso k).hom = N.neutral.genericTorusMap U s at hf
    rw [heT, heS] at hf
    rw [H.innerIso_mul_hom]
    simp only [iT, Category.assoc] at hf ⊢
    rw [hf, ← Category.assoc, show CommGroupScheme.groupHom eS.inv ≫
      CommGroupScheme.groupHom eS.hom = 𝟙 S.toGrp from congrArg CommGroupScheme.groupHom eS.inv_hom_id,
      Category.id_comp]
  · intro x hx
    have hk' : k ∈ N.full.integralPoints := N.neutralPoints_le_full (N.neutralPoints_eq ▸ hk)
    rw [hN] at hk'
    change (k * g) • B.apartmentMap x = g • B.apartmentMap x
    rw [mul_smul]
    exact B.apartment.mem_pointwiseFixer.mp hk'.2 _ ⟨x, hx, rfl⟩

/-- Two points fixed by the bounded points of the same split subtorus lie in
one apartment whose maximal split torus contains the subtorus. -/
theorem exists_translatedApartment_of_unitFixed_pair (i : S.toGrp ⟶ H) (hi : IsSplitSubtorus i)
    (x y : B.ReducedBuilding)
    (hx : ∀ s ∈ characterValuationKernel v S.toGrp, rationalPoints.map i s • x = x)
    (hy : ∀ s ∈ characterValuationKernel v S.toGrp, rationalPoints.map i s • y = y) :
    ∃ (g : rationalPoints H) (f : S ⟶ B.S) (a b : B.Apartment),
      CommGroupScheme.groupHom f ≫ B.i ≫ (H.innerIso g).hom = i ∧
        B.translatedApartmentMap g a = x ∧ B.translatedApartmentMap g b = y := by
  obtain ⟨g, a, b, ha, hb⟩ := commonApartments F H B x y
  obtain ⟨h, f, hf, he⟩ := exists_translatedApartment_of_unitFixed B i hi g {a, b}
    ⟨a, Set.mem_insert _ _⟩ (fun l => (Set.toFinite {a, b}).image l |>.bddAbove) (by
      intro z hz s hs
      rcases Set.mem_insert_iff.mp hz with hz | hz
      · change B.translatedApartmentMap g a = x at ha
        rw [hz, ha]
        exact hx s hs
      · change B.translatedApartmentMap g b = y at hb
        rw [Set.mem_singleton_iff.mp hz, hb]
        exact hy s hs)
  exact ⟨h, f, a, b, hf, (he a (Set.mem_insert _ _)).trans ha,
    (he b (Set.mem_insert_of_mem _ (Set.mem_singleton _))).trans hb⟩

end Langlands.Geometry.Building.MaximalUnramified
