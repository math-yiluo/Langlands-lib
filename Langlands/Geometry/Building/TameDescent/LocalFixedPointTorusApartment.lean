import Langlands.BruhatTits.IntegralModels.DepthZeroInduction
import Langlands.Geometry.Building.FullValidity.UnramifiedDescent
import Langlands.Geometry.Building.UnramifiedUnitFixedNeutralTorus
import Langlands.GroupScheme.IntegralModel.ConnectedFibreDescent
import Langlands.GroupScheme.IntegralModel.HenselianTransporter
import Langlands.GroupScheme.Rational.MaximalSplitTorusExtension
import Langlands.GroupScheme.Torus.HenselianSplitSubgroupLifting
import Langlands.GroupScheme.Torus.HenselianSplitTorusConjugacy

/-! # A local apartment through a point fixed by unramified torus units -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable Langlands.BruhatTits.IntegralModels

namespace Langlands.GroupScheme.IntegralModel

set_option maxHeartbeats 1300000 in
/-- Conjugate a closed split subtorus into a split reference torus with maximal
split residue fibre, using a point of the integral model. -/
theorem exists_integralPoint_subtorus_factor
    {R k : Type u} [CommRing R] [IsDomain R] [HenselianLocalRing R] [Field k]
    [Algebra R k] [IsFractionRing R k]
    {H : GroupScheme (Spec (CommRingCat.of k))} (M : IntegralModel R k H)
    (hM : M.IsSmooth) [ConnectedSpace M.specialFibre.X.left]
    {S T : CommGroupScheme (Spec (CommRingCat.of R))}
    (s : S.toGrp ⟶ M.group) (t : T.toGrp ⟶ M.group)
    (hs : IsClosedSubgroup s) (hS : IsSplitTorus S.toGrp) (hT : IsSplitTorus T.toGrp)
    (ht : IsMaximalSplitTorus (T := (CommGroupScheme.baseChange (residueBaseMap R)).obj T)
      ((GroupScheme.baseChange (residueBaseMap R)).map t)) :
    ∃ (g : rationalPoints H), g ∈ M.integralPoints ∧
      ∃ f : (CommGroupScheme.baseChange (Spec.algebraMap R k)).obj S ⟶
          (CommGroupScheme.baseChange (Spec.algebraMap R k)).obj T,
        CommGroupScheme.groupHom f ≫ M.genericHom t ≫ (H.innerIso g).hom = M.genericHom s := by
  let b := residueBaseMap R
  let B := GroupScheme.baseChange b
  let C := CommGroupScheme.baseChange b
  let : Smooth M.group.X.hom := hM
  let : Smooth M.specialFibre.X.hom := inferInstanceAs (Smooth (pullback.snd M.group.X.hom b))
  let : IsAffineHom M.specialFibre.X.hom :=
    inferInstanceAs (IsAffineHom (pullback.snd M.group.X.hom b))
  obtain ⟨U, i, hi, a, ha⟩ := exists_maximalSplitTorus_extension M.specialFibre
    (T := C.obj S) (B.map s) ⟨hS.baseChange b, hs.baseChange b⟩
  obtain ⟨g₀, e₀, he₀⟩ := smoothMaximalSplitTorusConjugacy (IsLocalRing.ResidueField R)
    M.specialFibre (C.obj T) U (B.map t) i ht hi
  let a₀ := a ≫ e₀.inv
  have ha₀ : (a₀ ≫ B.map t) ≫ (M.specialFibre.innerIso g₀).hom = B.map s := by
    change ((a ≫ e₀.inv) ≫ B.map t) ≫ (M.specialFibre.innerIso g₀).hom = _
    rw [Category.assoc, Category.assoc, he₀, Iso.inv_hom_id_assoc, ha]
  have ha₀closed : IsClosedSubgroup a₀ := by
    apply IsClosedSubgroup.of_comp
      ((ht.isSplitSubtorus.2).comp_iso (M.specialFibre.innerIso g₀))
    rw [← Category.assoc, ha₀]
    exact hs.baseChange b
  let : Smooth T.toGrp.X.hom := hT.smooth
  let : IsAffineHom T.toGrp.X.hom := hT.isReductive.isAffineHom
  obtain ⟨f, -, hf⟩ := exists_closed_splitHom_lift
    (IsLocalRing.residue_surjective (R := R)) S.toGrp T.toGrp hS a₀ ha₀closed
  have hTransport : PointwiseSchemeAction.IsTransporter (B.map s) (B.map (f ≫ t)) g₀ := by
    apply PointwiseSchemeAction.isTransporter_of_comp_innerIso_eq
    rw [Functor.map_comp, show B.map f = a₀ from hf, ha₀]
  let c : Over.mk b ⟶ (Over.map b).obj (Over.mk (𝟙 (Spec (CommRingCat.of
      (IsLocalRing.ResidueField R))))) := Over.homMk (𝟙 _) (by simp)
  let g := M.henselianTransporter s (f ≫ t) hS hM IsLocalRing.residue_surjective
    (c ≫ baseChangePointsEquiv b M.group _ g₀) ((hTransport.baseChangePointsEquiv b).restrict c)
  refine ⟨g.genericPoint, g.genericPoint_mem_integralPoints,
    Additive.ofMul ((GroupScheme.baseChange (Spec.algebraMap R k)).map f), ?_⟩
  change (GroupScheme.baseChange (Spec.algebraMap R k)).map f ≫ M.genericHom t ≫
    (H.innerIso g.genericPoint).hom = M.genericHom s
  have hg := g.generic_comm
  simp only [IntegralModel.genericHom, Functor.map_comp, Category.assoc] at hg ⊢
  exact hg

end Langlands.GroupScheme.IntegralModel

namespace Langlands.Geometry.Building.KPBuildingDatum

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
  {H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom H.X.hom]

local notation "K" => inertiaFixedField k
local notation "HK" => baseChanged k K H

/-- Given the unramified model comparison, a split torus whose unramified units fix
the image of a local building point factors through the maximal split torus of
a local chart through that point. -/
def HasApartmentsForUnitFixedSplitTori (D : KPBuildingDatum H) : Prop :=
  ∀ (C : MaximalUnramified.BuildingData k HK)
    (e : D.base.ReducedBuilding → C.ReducedBuilding)
    (E : UnramifiedZeroDatum k HK), D.HasUnramifiedModelComparison C e E →
    ∀ {S : CommGroupScheme (Spec (CommRingCat.of k))} (i : S.toGrp ⟶ H),
      IsSplitSubtorus i →
      ∀ y : D.base.ReducedBuilding, IsFixedByUnramifiedTorusUnits k i (e y) →
        ∃ (h : rationalPoints H) (f : S ⟶ D.base.S) (a : D.base.Apartment),
          CommGroupScheme.groupHom f ≫ D.base.i ≫ (H.innerIso h).hom = i ∧
          D.base.translatedApartmentMap h a = y

set_option maxHeartbeats 1600000 in
/-- The Bruhat–Tits model axioms give local apartments for unit-fixed split tori. -/
theorem exists_apartment_of_unitFixed_splitTorus
    (D : KPBuildingDatum H) (hD : D.models.SatisfiesModelAxioms D.base) :
    D.HasApartmentsForUnitFixedSplitTori := by
  intro C e E hModel S i hi y hy
  let B := D.base.toValuationBuildingData
  obtain ⟨h₀, w₀, hPoint⟩ := B.exists_smul_apartmentMap y
  change B.translatedApartmentMap h₀ w₀ = y at hPoint
  let Ω := BuildingModelIndex.ofApartment (B := B) h₀ {w₀} (Set.singleton_nonempty _)
    (fun f => by rw [Set.image_singleton]; exact bddAbove_singleton)
  have hΩ : Ω.val = {y} := by
    change B.translatedApartmentMap h₀ '' {w₀} = {y}
    rw [Set.image_singleton, hPoint]
  let N := D.models.model Ω
  have hΩbounded : IsNonemptyBoundedApartmentSubset B Ω.val := by
    exact ⟨h₀, {w₀}, Set.singleton_nonempty _,
      fun f => by rw [Set.image_singleton]; exact bddAbove_singleton, rfl⟩
  obtain ⟨N', hFull, -, ⟨eFull⟩, -, -, -⟩ := hModel Ω hΩbounded
  have hFix : characterValuationKernel (MaximalUnramified.valuation k) HK ⊓
      fixingSubgroup (rationalPoints HK) (e '' Ω.val) ≤ N.full.baseChangeUnramified.integralPoints := by
    rw [eFull.integralPoints_eq, hFull]
    exact le_rfl
  have hZ : ∀ z ∈ e '' Ω.val, IsFixedByUnramifiedTorusUnits k i z := by
    rw [hΩ, Set.image_singleton]
    intro z hz
    rwa [Set.mem_singleton_iff.mp hz]
  let L := unitFixedNeutralTorusData i hi N (e '' Ω.val) hZ hFix
  let T := D.models.torus Ω h₀ {w₀} rfl
  have hT := hD.torus_clause Ω h₀ {w₀} rfl
  let : ConnectedSpace N.neutral.specialFibre.X.left :=
    N.neutral.hasConnectedSpecialFibre_of_hasConnectedFibres N.neutral_connectedFibres
  let : HenselianLocalRing ↥𝒪[k] := henselianLocalRing_integer
  obtain ⟨g, hg, f, hf⟩ := N.neutral.exists_integralPoint_subtorus_factor N.neutral_smooth
    L.inclusion T.inclusion L.closed L.isSplit hT.1.1 hT.2
  let eT : (CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[k] k)).obj T.torus ≅ D.base.S :=
    CommGroupScheme.isoOfGroupIso T.genericIso
  refine ⟨g * h₀, L.genericIso.inv ≫ f ≫ eT.hom, w₀, ?_, ?_⟩
  · have hL : N.neutral.genericHom L.inclusion =
        CommGroupScheme.groupHom L.genericIso.hom ≫ i := L.generic_comm
    have href : N.neutral.genericHom T.inclusion =
        CommGroupScheme.groupHom eT.hom ≫ D.base.i ≫ (H.innerIso h₀).hom := T.generic_comm
    have hLL : CommGroupScheme.groupHom L.genericIso.inv ≫
        CommGroupScheme.groupHom L.genericIso.hom = 𝟙 S.toGrp :=
      congrArg CommGroupScheme.groupHom L.genericIso.inv_hom_id
    rw [hL, href] at hf
    change CommGroupScheme.groupHom L.genericIso.inv ≫ CommGroupScheme.groupHom f ≫
      CommGroupScheme.groupHom eT.hom ≫ D.base.i ≫ (H.innerIso (g * h₀)).hom = i
    rw [H.innerIso_mul_hom]
    simp only [Category.assoc] at hf ⊢
    rw [hf, ← Category.assoc, hLL, Category.id_comp]
  · have hMem := (hD.neutral_points Ω).le hg
    have hFixG := (B.apartment.mem_pointwiseFixer.mp hMem.1) y (by rw [hΩ]; exact Set.mem_singleton _)
    change (g * h₀) • B.apartmentMap w₀ = y
    rw [mul_smul, show h₀ • B.apartmentMap w₀ = y from hPoint, hFixG]

end Langlands.Geometry.Building.KPBuildingDatum
