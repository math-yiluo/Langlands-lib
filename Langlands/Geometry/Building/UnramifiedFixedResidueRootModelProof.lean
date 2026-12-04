import Langlands.Geometry.Building.UnramifiedFixedResidueRootModelStatement
import Langlands.BruhatTits.IntegralModels.UnramifiedRootIntersectionReduction
import Langlands.BruhatTits.IntegralModels.QuotientRootCoefficientDescent
import Langlands.BruhatTits.IntegralModels.UnramifiedQuotientBaseChange
import Langlands.BruhatTits.IntegralModels.UnramifiedNearbyParabolicComparisons
import Langlands.BruhatTits.IntegralModels.UnramifiedRecoveredTorusClause
import Langlands.BruhatTits.IntegralModels.UnramifiedRootIntegrality
import Langlands.BruhatTits.IntegralModels.CommonTorusQuotientMaximality
import Langlands.Geometry.Building.UnramifiedRootRadicalPositivity
import Langlands.Geometry.Building.UnramifiedAffineRootRestrictionReduction
import Langlands.Geometry.Building.RootValueTorusFieldRestriction

/-! # Proof of fixed-point residue-root models -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
open Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable
open Langlands.BruhatTits.IntegralModels

namespace Langlands.Geometry.Building

private theorem exists_pos_le_withTop {v : WithTop ℝ} (hv : 0 < v) :
    ∃ r : ℝ, 0 < r ∧ (r : WithTop ℝ) ≤ v := by
  induction v using WithTop.recTopCoe with
  | top => exact ⟨1, one_pos, le_top⟩
  | coe r => exact ⟨r, WithTop.coe_pos.mp hv, le_rfl⟩

private theorem torusRestrictedRootDepthSubgroup_le_of_pos
    {k : Type u} [Field k] {S T : CommGroupScheme (Spec (CommRingCat.of k))}
    {H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom H.X.hom]
    {i : T.toGrp ⟶ H} [Mono i.hom.hom.left] {φ : RootFunctionFamily T H}
    (hφ : IsRootDatumValuation i φ) (f : S ⟶ T) (a : characterLattice S)
    {r : ℝ} (hr : 0 < r) (P : Subgroup (rationalPoints H))
    (hP : ∀ b : relativeRoots i, ∀ {g : rationalPoints H},
      g ∈ rootGroupPoints i b → 0 < φ b g → g ∈ P) :
    torusRestrictedRootDepthSubgroup hφ f a r ≤ P := by
  refine iSup_le fun χ => iSup_le fun hχ => iSup_le fun m => iSup_le fun hm => iSup_le fun _ => ?_
  intro g hg
  have hmr : ((0 : ℝ) : WithTop ℝ) < ((m * r : ℝ) : WithTop ℝ) :=
    WithTop.coe_lt_coe.mpr (mul_pos (Nat.cast_pos.mpr hm) hr)
  exact hP ⟨χ, hχ⟩ hg.1 (hmr.trans_le hg.2)

private theorem mem_positivePoints_of_pos_of_rootFixerIntersections
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom H.X.hom]
    {B : MaximalUnramified.BuildingData F H} {z : B.Apartment}
    {M : RelativeComponentModelData (fixedFieldIntegers F) (inertiaFixedField F) H}
    (hinter : HasRootFixerIntersections B {z} M)
    (A : IntegralTorusData M B.S B.i) (hA : IsSplitTorus A.torus.toGrp)
    (Q : SpecialFibreQuotientData M) (hQ : Q.IsReductiveQuotient)
    (b : relativeRoots B.i) {g : rationalPoints H} (hg : g ∈ rootGroupPoints B.i b)
    (hpos : 0 < z.val b g) : g ∈ Q.positivePoints := by
  have hfix : g ∈ B.apartment.rootFixer b {z} := by
    rw [B.apartment.rootFixer_singleton]
    exact ⟨hg, hpos.le⟩
  have hint : g ∈ M.neutral.integralPoints := by
    rw [← hinter b] at hfix
    exact hfix.2
  exact (mem_positivePoints_iff_of_rootFixerIntersections hinter (Set.singleton_nonempty z)
    A hA Q hQ b hg hint).mpr ⟨z, rfl, KPApartmentData.mem_filtrationPlus.mpr ⟨hg, hpos⟩⟩

section Recovered

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [Smooth G.X.hom]

private instance residueRootExtendedAffine :
    IsAffineHom (baseChanged F (inertiaFixedField F) G).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom
    (algebraBaseMap F (inertiaFixedField F)))
  infer_instance

local instance residueRootIntegerAlgebra : Algebra ↥𝒪[F] (fixedFieldIntegers F) :=
  Valuation.HasExtension.instAlgebraInteger
    (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)

local instance residueRootIntegerTower :
    IsScalarTower ↥𝒪[F] (fixedFieldIntegers F) (inertiaFixedField F) :=
  Valuation.HasExtension.instIsScalarTowerInteger
    (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)

local instance residueRootIntegerLocalHom :
    IsLocalHom (algebraMap ↥𝒪[F] (fixedFieldIntegers F)) :=
  haveI : IsLocalHom (algebraMap F (inertiaFixedField F)) :=
    isLocalHom_of_exists_map_ne_one ⟨0, by simp⟩
  Valuation.HasExtension.instIsLocalHomValuationInteger
    (vR := ValuativeRel.valuation F) (vS := fixedFieldValuation F)

variable
  (hG : IsConnectedReductive G)
  (L : RelativeComponentModelData ↥𝒪[F] F G)
  (E : RelativeComponentModelData (fixedFieldIntegers F) (inertiaFixedField F)
    (baseChanged F (inertiaFixedField F) G))
  (e : UnramifiedComponentModelRecovery L E)
  {S T : CommGroupScheme (Spec (CommRingCat.of F))}
  {iS : S.toGrp ⟶ G} [Mono iS.hom.hom.left] {iT : T.toGrp ⟶ G}
  [Mono ((GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).map iT).hom.hom.left]
  (hiT : IsMaximalSplitTorus
    (T := (CommGroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).obj T)
    ((GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).map iT))
  (D : KPApartmentData
    (S := (CommGroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).obj T)
    ((GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).map iT)
    (IntegerValuation.order (MaximalUnramified.valuation F)))
  (C : CentralizerDatum
    (S := (CommGroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).obj T)
    ((GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).map iT))
  (hDC : IntegerValuation.IsOmegaCompatible (MaximalUnramified.valuation F) D C)
  (f : S ⟶ T) (hf : CommGroupScheme.groupHom f ≫ iT = iS)
  (hS : IsSplitTorus S.toGrp)
  (hopp : RelativeRoot.HasOppositeFactorPairs
    (T := (CommGroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).obj T)
    ((GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).map iT))
  (x : D.Apartment)
  (hfull : E.full.integralPoints =
    characterValuationKernel (MaximalUnramified.valuation F)
        (baseChanged F (inertiaFixedField F) G) ⊓
      D.pointwiseFixer (D.apartmentMap '' ({x} : Set D.Apartment)))

omit [Smooth G.X.hom]
    [Mono ((GroupScheme.baseChange
      (algebraBaseMap F (inertiaFixedField F))).map iT).hom.hom.left] in
private theorem rootForm_comp_eq_zero_of_zero_restriction
    (b : relativeRoots (T := (CommGroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).obj T)
      ((GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).map iT))
    (hb : (CommGroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).map f ≫ b.val =
      characterLattice.baseChange (algebraBaseMap F (inertiaFixedField F)) S 0) :
    (rootForm (S := (CommGroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).obj T)
      ((GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).map iT) b).comp
        (torusFieldTranslationMap F (inertiaFixedField F) f iT hS) = 0 := by
  apply LinearMap.ext
  intro v
  exact (eval_descentCocharacterMap_of_comp_eq hS f b.val 0 hb v).trans (eval_zero_char v)

include hG e hiT C hDC hfull

omit [Smooth G.X.hom] in
set_option maxHeartbeats 400000 in
/-- The full integral points of the base change of the recovered lower model
are the upper full fixer of the point. -/
theorem baseChange_full_integralPoints_of_recovery :
    (L.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).full.integralPoints =
      characterValuationKernel (MaximalUnramified.valuation F)
          (baseChanged F (inertiaFixedField F) G) ⊓
        (MaximalUnramified.buildingDataOfApartment hG hiT D C hDC).pointwiseFixer
          ((MaximalUnramified.buildingDataOfApartment hG hiT D C hDC).apartmentMap ''
            ({x} : Set D.Apartment)) := by
  dsimp only [MaximalUnramified.buildingDataOfApartment, IntegerValuationBuildingData.pointwiseFixer,
    IntegerValuationBuildingData.apartmentMap]
  change L.full.baseChangeUnramified.integralPoints = _
  set_option backward.isDefEq.respectTransparency true in
  with_reducible exact e.full_integralPoints_eq.trans hfull

omit [Smooth G.X.hom] in
/-- The base change of the recovered lower model has the root-fixer
intersections of the point. -/
theorem baseChange_hasRootFixerIntersections :
    HasRootFixerIntersections (MaximalUnramified.buildingDataOfApartment hG hiT D C hDC)
      ({x} : Set D.Apartment) (L.baseChange (fixedFieldIntegers F) (inertiaFixedField F)) :=
  fun b => rootGroupPoints_inf_unramifiedNeutral_eq_rootFixer
    (MaximalUnramified.buildingDataOfApartment hG hiT D C hDC)
    (L.baseChange (fixedFieldIntegers F) (inertiaFixedField F)) {x}
    (baseChange_full_integralPoints_of_recovery hG L E e hiT D C hDC x hfull) b

/-- The prescribed upper torus as a closed split torus of the neutral model of
the base change of the recovered lower model. -/
def baseChangeApartmentTorus :
    IntegralSplitTorusData
      (L.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).neutral
      (MaximalUnramified.buildingDataOfApartment hG hiT D C hDC).i :=
  (unramifiedIntegralSplitTorusData (MaximalUnramified.buildingDataOfApartment hG hiT D C hDC)
    (L.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).full {x}
    (baseChange_full_integralPoints_of_recovery hG L E e hiT D C hDC x hfull)).factorNeutral
      (L.baseChange (fixedFieldIntegers F) (inertiaFixedField F))

omit [Smooth G.X.hom] in
/-- The inclusion of the prescribed upper torus is a closed subgroup. -/
theorem baseChangeApartmentTorus_isClosedSubgroup :
    IsClosedSubgroup (baseChangeApartmentTorus hG L E e hiT D C hDC x hfull).inclusion :=
  (unramifiedIntegralSplitTorusData (MaximalUnramified.buildingDataOfApartment hG hiT D C hDC)
    (L.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).full {x}
    (baseChange_full_integralPoints_of_recovery hG L E e hiT D C hDC x hfull)).factorNeutral_isClosedSubgroup
      (L.baseChange (fixedFieldIntegers F) (inertiaFixedField F))
      (unramifiedIntegralSplitTorusData_isClosedSubgroup _ _ _ _)

omit [Mono iS.hom.hom.left] in
set_option maxHeartbeats 400000 in
set_option allowUnsafeReducibility true in
attribute [local reducible] MaximalUnramified.buildingDataOfApartment in
include hf in
/-- **Strictly positive restricted depth reduces into the radical.** -/
theorem mem_positivePoints_of_pos_restrictedDepth
    (Q₀ : SpecialFibreQuotientData L) (hQ₀ : Q₀.IsReductiveQuotient)
    {a : characterLattice S} (ha : a ∈ relativeRoots iS)
    {g : rationalPoints G} (hg : g ∈ rootGroupPoints iS a)
    (hpos : 0 < torusFieldRestrictedRootFunctionFamily
      (k := F) (K := inertiaFixedField F) hS hiT.isSplitSubtorus.1 hopp
      (D.isRootDatumValuation_of_mem x.mem)
      ((CommGroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).map f) a g) :
    g ∈ Q₀.positivePoints := by
  let : IsDiscreteValuationRing (fixedFieldIntegers F) :=
    fixedFieldIntegersIsDVR_of_valuesFromBase F (fixedFieldValuesFromBase F)
  let C' := MaximalUnramified.buildingDataOfApartment hG hiT D C hDC
  have hinter := baseChange_hasRootFixerIntersections hG L E e hiT D C hDC x hfull
  let A'' := baseChangeApartmentTorus hG L E e hiT D C hDC x hfull
  have hQ'' := Q₀.isReductiveQuotient_unramifiedBaseChange hQ₀
  apply (Q₀.mem_positivePoints_iff_unramifiedBaseChange hQ₀ g).mpr
  have hfactor : CommGroupScheme.groupHom
        ((CommGroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).map f) ≫
        (GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).map iT =
      (GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).map iS := by
    rw [← hf, CategoryTheory.Functor.map_comp]
    rfl
  obtain ⟨r, hr0, hr⟩ := exists_pos_le_withTop hpos
  have hgf : g ∈ rootFiltration iS (torusFieldRestrictedRootFunctionFamily
      (k := F) (K := inertiaFixedField F) hS hiT.isSplitSubtorus.1 hopp
      (D.isRootDatumValuation_of_mem x.mem)
      ((CommGroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).map f)) a r :=
    ⟨hg, hr⟩
  have filtration := rootFiltration_torusFieldRestrictedRootFunctionFamily iS hS hiT.isSplitSubtorus.1
    hopp (D.isRootDatumValuation_of_mem x.mem) _ hfactor a ha r
  have hupper := filtration.le hgf
  unfold torusFieldRestrictedRootDepthSubgroup at hupper
  have rootPositive := mem_positivePoints_of_pos_of_rootFixerIntersections (B := C') (z := x)
    hinter A''.toIntegralTorusData A''.isSplit Q₀.unramifiedBaseChange hQ''
  have valuation := D.isRootDatumValuation_of_mem x.mem
  have bound := torusRestrictedRootDepthSubgroup_le_of_pos valuation
    ((CommGroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).map f)
    (characterLattice.baseChange (algebraBaseMap F (inertiaFixedField F)) S a) hr0
    Q₀.unramifiedBaseChange.positivePoints rootPositive
  exact SetLike.coe_subset_coe.mpr bound (Subgroup.mem_comap.mp hupper)

omit [Smooth G.X.hom] [Mono iS.hom.hom.left] in
set_option maxHeartbeats 400000 in
set_option allowUnsafeReducibility true in
attribute [local reducible] MaximalUnramified.buildingDataOfApartment in
include hf in
/-- **Upper affine roots vanishing at the point give roots of the reductive
quotient.** The relative root is the restriction of the derivative of the upper
affine root, and its root form is exactly the pulled-back derivative. -/
theorem exists_quotient_root_of_vanishing_affineRoot
    (T₀ : IntegralTorusData L S iS) (hT₀ : IsSplitTorus T₀.torus.toGrp)
    (Q₀ : SpecialFibreQuotientData L) (hQ₀ : Q₀.IsReductiveQuotient)
    (ψ : D.affineRoots) (hψx : ψ.val x = 0)
    (hne : ψ.val.linear.comp (torusFieldTranslationMap F (inertiaFixedField F) f iT hS) ≠ 0) :
    ∃ (b : relativeRoots
        (T := (CommGroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).obj T)
        ((GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).map iT))
      (a : relativeRoots iS),
      ψ.val.linear = rootForm
          (S := (CommGroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).obj T)
          ((GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).map iT) b ∧
        (CommGroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).map f ≫ b.val =
          characterLattice.baseChange (algebraBaseMap F (inertiaFixedField F)) S a.val ∧
        T₀.characterSpecialization hT₀ a ∈
          relativeRoots (T₀.specialFibreInclusion ≫ Q₀.projection) := by
  let : IsDiscreteValuationRing (fixedFieldIntegers F) :=
    fixedFieldIntegersIsDVR_of_valuesFromBase F (fixedFieldValuesFromBase F)
  let : HenselianLocalRing (fixedFieldIntegers F) := fixedFieldIntegersIsHenselian F
  let : IsAlgClosed (IsLocalRing.ResidueField (fixedFieldIntegers F)) :=
    (fixedFieldResidueIsAlgClosure F).1
  have := unramifiedResidue_isAlgebraic (F := F)
  have := unramifiedResidue_isSeparable (F := F)
  let : LocallyOfFiniteType Q₀.quotient.X.hom := by
    have : Smooth Q₀.quotient.X.hom := hQ₀.2.2.smooth
    infer_instance
  let B := MaximalUnramified.buildingDataOfApartment hG hiT D C hDC
  let M := L.baseChange (fixedFieldIntegers F) (inertiaFixedField F)
  have hinter := baseChange_hasRootFixerIntersections hG L E e hiT D C hDC x hfull
  let A'' := baseChangeApartmentTorus hG L E e hiT D C hDC x hfull
  let U := A''.toIntegralTorusData
  have hUsplit : IsSplitTorus U.torus.toGrp := A''.isSplit
  have hA''c := baseChangeApartmentTorus_isClosedSubgroup hG L E e hiT D C hDC x hfull
  have hQ' : (Q₀.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).IsReductiveQuotient :=
    Q₀.isReductiveQuotient_baseChange _ _ hQ₀
  set_option backward.isDefEq.respectTransparency true in
  with_reducible
    have hupper := @exists_quotient_root_of_incidentAffineRoot_of_rootFixerIntersections
      F _ _ _ _ (baseChanged F (inertiaFixedField F) G) residueRootExtendedAffine B M x
      hinter U hUsplit _ hQ' ψ.val ψ.property hψx
    obtain ⟨b, hblin, hbroot⟩ := hupper
  have hf' : CommGroupScheme.groupHom
        ((CommGroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).map f) ≫
        (GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).map iT =
      (GroupScheme.baseChange (Spec.algebraMap F (inertiaFixedField F))).map iS := by
    rw [← hf, CategoryTheory.Functor.map_comp]
    rfl
  have htorusMap := exists_torusHom_of_baseChange (fixedFieldIntegers F)
    (inertiaFixedField F) T₀ (CommGroupScheme.groupHom
      ((CommGroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).map f))
    hT₀ A'' hA''c hf'
  obtain ⟨ρ, hρ, hρg⟩ := htorusMap
  let ψb := (U.genericCharacterEquiv hUsplit).symm b.val
  have hψb : U.genericCharacter ψb = b.val :=
    (U.genericCharacterEquiv hUsplit).apply_symm_apply b.val
  let m := (characterLattice.baseChangeEquiv (Spec.algebraMap ↥𝒪[F] (fixedFieldIntegers F))
    T₀.torus hT₀).symm (ρ ≫ ψb)
  have hm : characterLattice.baseChange (Spec.algebraMap ↥𝒪[F] (fixedFieldIntegers F))
      T₀.torus m = ρ ≫ ψb :=
    (characterLattice.baseChangeEquiv (Spec.algebraMap ↥𝒪[F] (fixedFieldIntegers F))
      T₀.torus hT₀).apply_symm_apply _
  have hgen := baseChange_genericCharacter_eq_of_baseChangeComparisonGenericMap
    (fixedFieldIntegers F) (inertiaFixedField F) T₀ U
    (CommGroupScheme.groupHom
      ((CommGroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).map f))
    ρ hρg m ψb hm
  have hgen' := hgen.trans (congrArg
    (fun b => (CommGroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).map f ≫ b)
    hψb)
  have hres : (CommGroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).map f ≫
      b.val = characterLattice.baseChange (algebraBaseMap F (inertiaFixedField F)) S
        (T₀.genericCharacter m) := hgen'.symm
  let P := torusFieldTranslationMap F (inertiaFixedField F) f iT hS
  have hm0 : m ≠ 0 := by
    intro hm0
    apply hne
    have ha0 : T₀.genericCharacter m = 0 := by
      rw [hm0]
      exact AddEquiv.map_zero (T₀.genericCharacterEquiv hT₀)
    have hzero := hres.trans
      (congrArg (characterLattice.baseChange (algebraBaseMap F (inertiaFixedField F)) S) ha0)
    set_option backward.isDefEq.respectTransparency true in
    with_reducible
      have hcomp := congrArg (fun l : _ →ₗ[ℝ] ℝ => l.comp P) hblin
      have hform := rootForm_comp_eq_zero_of_zero_restriction (iT := iT) f hS b hzero
      exact hcomp.trans hform
  have hψroot : U.specialCharacterEquiv hUsplit ψb ∈
      roots (U.specialFibreInclusion ≫
        (Q₀.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).projection) := by
    have hspec := (congrArg (U.characterSpecialization hUsplit)
      hψb.symm).trans
      (U.characterSpecialization_genericCharacter hUsplit ψb)
    have hspecial := Eq.mp (congrArg (· ∈ relativeRoots
      (U.specialFibreInclusion ≫
        (Q₀.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).projection)) hspec) hbroot
    exact hspecial
  have hroot := T₀.specialCharacter_mem_roots_of_baseChange (fixedFieldIntegers F)
    (inertiaFixedField F) hT₀ Q₀ U hUsplit ρ hρ m ψb hm hm0 hψroot
  have hroot' : T₀.characterSpecialization hT₀ (T₀.genericCharacter m) ∈
      relativeRoots (T₀.specialFibreInclusion ≫ Q₀.projection) := by
    have hspec := T₀.characterSpecialization_genericCharacter hT₀ m
    exact Eq.mpr (congrArg (· ∈ relativeRoots (T₀.specialFibreInclusion ≫ Q₀.projection)) hspec) hroot
  have ha : T₀.genericCharacter m ∈ relativeRoots iS :=
    (T₀.mem_relativeRoots_characterSpecialization_iff hT₀ _).mp
      (Q₀.relativeRoots_subset_specialFibre hQ₀ T₀ hT₀ hroot')
  set_option backward.isDefEq.respectTransparency true in
  with_reducible exact ⟨b, ⟨T₀.genericCharacter m, ha⟩, hblin, hres, hroot'⟩

end Recovered

set_option maxHeartbeats 400000 in
/-- **Fixed-point residue-root models.** At every Galois-fixed point of the
upper apartment, the recovered singleton fixer model, its closed split integral
torus and the actual reductive quotient of its special fibre satisfy all six
clauses of `UnramifiedFixedResidueRootModelStatement`. -/
theorem unramifiedFixedResidueRootModel :
    UnramifiedFixedResidueRootModelStatement.{u} := by
  intro F _ _ _ _ G hG S iS hiS T iT f hf
  let hAffine : IsAffineHom G.X.hom := hG.isAffineHom
  let hSmooth : Smooth G.X.hom := hG.smooth
  have hMonoS := mono_of_isMaximalSplitTorus hiS
  intro hiT
  have hMono : Mono ((GroupScheme.baseChange
    (algebraBaseMap F (inertiaFixedField F))).map iT).hom.hom.left :=
      mono_of_isMaximalSplitTorus hiT
  intro hE D C hDC fixed φ P Q x hx
  let : HenselianLocalRing ↥𝒪[F] := henselianLocalRing_integer
  have hGK : IsConnectedReductive (baseChanged F (inertiaFixedField F) G) :=
    hG.baseChange_of_algebraicExtension
  have hS := hiS.isSplitSubtorus.1
  have hT := hiT.isSplitSubtorus.1
  have models := unramifiedFixedRecoveredParabolicModels.{u}
  unfold UnramifiedFixedRecoveredParabolicModelsStatement at models
  set_option backward.isDefEq.respectTransparency true in
  with_reducible
    have hex := models F G hG S iS hiS T iT f hf hiT hE D C hDC x hx
    obtain ⟨L, E, e, hfull, hnear⟩ := hex
  have recoverTorus := @exists_closedSplitIntegralTorus_of_fullRecovery
    F _ _ _ _ G _ S T iS iT f hMono
  set_option backward.isDefEq.respectTransparency true in
  with_reducible
    have htorus := recoverTorus D C hiS hf hDC L E e {x} hfull
    obtain ⟨T₀, hT₀⟩ := htorus
  have hquot := SpecialFibreQuotientData.exists_isReductiveQuotient L
  obtain ⟨Q₀, hQ₀⟩ := hquot
  have hsplit := hT₀.1
  have hclosed := hT₀.2
  have hrad := hQ₀.1
  have hclause := T₀.satisfiesTorusClause_of_generic hG hiS hT₀
  have hmax := hclause.2
  set_option backward.isDefEq.respectTransparency true in
  with_reducible refine ⟨L, T₀, hsplit, Q₀, hclosed, hmax, hQ₀, ?_, ?_, ?_⟩
  · let : Smooth Q₀.radical.X.hom := hQ₀.1.smooth
    let : ConnectedSpace Q₀.radical.X.left := hQ₀.1.connectedSpace
    let : Smooth Q₀.quotient.X.hom := hQ₀.2.2.smooth
    let : IsAffineHom L.neutral.specialFibre.X.hom := by
      change IsAffineHom (CategoryTheory.Limits.pullback.snd L.neutral.group.X.hom
        (IntegralModel.residueBaseMap ↥𝒪[F]))
      infer_instance
    let : LocallyOfFiniteType L.neutral.specialFibre.X.hom := by
      change LocallyOfFiniteType
        (CategoryTheory.Limits.pullback.snd L.neutral.group.X.hom
          (IntegralModel.residueBaseMap ↥𝒪[F]))
      infer_instance
    exact (IsMaximalSplitTorus.comp_iff_of_perfect_field_unipotent_kernel
      Q₀.radicalInclusion hQ₀.1.isClosedSubgroup hQ₀.1.isUnipotent
      Q₀.projection hQ₀.2.1 T₀.specialFibreInclusion).mpr hclause.2
  · intro a ha g hg
    set_option backward.isDefEq.respectTransparency true in
    with_reducible
      have hint := @mem_neutral_integralPoints_iff_nonnegative_restrictedDepth F _ _ _ _
        G hAffine hSmooth L E e S T iS hMonoS iT hMono hGK hiT D f hf hS hE x hfull
        C hDC a ha g hg
      have hforward := @KPApartmentData.strictPositive_of_mem_positivePoints_of_parabolicRootComparisons
        ↥𝒪[F] F (inertiaFixedField F) _ _ _ _ _ _ _ _ S T G hAffine hSmooth iT hMono _
        D f hS hT hE iS L x hnear Q₀ hrad a ha g hg
      have hback := @mem_positivePoints_of_pos_restrictedDepth F _ _ _ _
        G hAffine hSmooth hG L E e S T iS iT hMono hiT D C hDC f hf hS hE x hfull Q₀ hQ₀ a ha g hg
      exact ⟨hint, hforward, hback⟩
  · intro ψ hψx hne
    set_option backward.isDefEq.respectTransparency true in
    with_reducible
      have hex := @exists_quotient_root_of_vanishing_affineRoot F _ _ _ _
        G hAffine hG L E e S T iS iT hMono hiT D C hDC f hf hS x hfull
        T₀ hsplit Q₀ hQ₀ ψ hψx hne
      obtain ⟨b, a, hblin, hres, hroot⟩ := hex
      refine ⟨a, hroot, 1, one_ne_zero, ?_⟩
      have heq := rootForm_comp_torusFieldTranslationMap_of_comp_eq hS f iS iT b a hres
      have hcomp := congrArg (fun l : _ →ₗ[ℝ] ℝ => l.comp P) hblin
      exact heq.symm.trans (hcomp.symm.trans (one_smul ℝ _).symm)

end Langlands.Geometry.Building
