import Langlands.Automorphic.BlockShapeConstantTerm
import Langlands.Automorphic.GeneralLinearStandardBlockL2CuspidalityStatement
import Langlands.Automorphic.GroupSchemeSingleParabolicL2Smoothing
import Langlands.Global.AdelicConstantTermTransitivity
import Langlands.Global.GeneralLinearStandardFamilyCompact

/-! # Relative cuspidality of a continuous block constant term -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Automorphic.DiscreteHeckeIsolation

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
  Langlands.GroupScheme
  RestrictionSplitCentre Langlands.Automorphic.GroupSchemeFunctions

private local instance (F : Type) [Field F] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

private local instance (F : Type) [Field F] (n : ℕ) :
    LocallyOfFiniteType (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  have := IsConnectedReductive.smooth (isConnectedReductive_generalLinear F (Fin n))
  inferInstance

variable (F : Type) [Field F] [NumberField F] (r : ℕ)

local notation "n" => r + 1
local notation "RF" => CommRingCat.of F
local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin n) RF
local notation "hG" => isConnectedReductive_generalLinear F (Fin n)
local notation "fam" => GeneralLinearStandardFamily.family F n
local notation "idx" => GeneralLinearStandardFamily.blockIndex F n
local notation "T" => canonicalTorus F G
local notation "i" => canonicalComponent F G
local notation "Q" => PositiveRationalQuotient F G T i
local notation "μQ" => positiveRationalQuotientHaarMeasure F G T i

omit [NumberField F] in
private theorem cuts_ssubset_of_blockIndex_lt {B C : GeneralLinear.BlockShape n}
    (h : idx C < idx B) : B.cuts ⊂ C.cuts := by
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro a ha
    by_contra hn
    have hC : GroupScheme.GeneralLinear.simpleRootCharacter F a ∈ (idx C).val := by
      change GroupScheme.GeneralLinear.simpleRootCharacter F a ∈
        GroupScheme.GeneralLinear.blockSimpleRoots F C
      rwa [GroupScheme.GeneralLinear.simpleRootCharacter_mem_blockSimpleRoots,
        GeneralLinear.BlockShape.mem_uncuts_iff]
    have hB : GroupScheme.GeneralLinear.simpleRootCharacter F a ∈
        GroupScheme.GeneralLinear.blockSimpleRoots F B := h.le hC
    rw [GroupScheme.GeneralLinear.simpleRootCharacter_mem_blockSimpleRoots,
      GeneralLinear.BlockShape.mem_uncuts_iff] at hB
    exact hB ha
  · intro hBC
    exact h.ne (congrArg idx (GeneralLinear.BlockShape.cuts_injective hBC.symm))

omit [NumberField F] in
private theorem range_standard_eq_blockParabolic (B : GeneralLinear.BlockShape n) :
    SubgroupFunctor.range ((fam).p (idx B)) =
      GroupScheme.GeneralLinear.blockParabolic (Fin n) RF (standardBlockWeight B.cuts) := by
  rw [GeneralLinearStandardFamily.range_p_blockIndex]
  have hw : standardBlockWeight B.cuts = GroupScheme.GeneralLinear.blockShapeWeight B := by
    funext a
    obtain ⟨j, b, rfl⟩ := GroupScheme.GeneralLinear.exists_eq_index B a
    rw [standardBlockWeight_on_index, GroupScheme.GeneralLinear.blockShapeWeight_index]
  rw [hw]
  ext X x
  change GroupScheme.GeneralLinear.pointsEquiv _ _ X x ∈ B.parabolic _ ↔
    GroupScheme.GeneralLinear.pointsEquiv _ _ X x ∈
      GroupScheme.GeneralLinear.blockParabolicSubgroup _ (GroupScheme.GeneralLinear.blockShapeWeight B)
  rw [GroupScheme.GeneralLinear.blockParabolicSubgroup_blockShapeWeight]

private def properParabolicOfStandardIndex (J : StandardIndex F G (fam).i (fam).ν)
    (hJ : SubgroupFunctor.range ((fam).p J) ≠ ⊤) : ProperRationalParabolic G :=
  ⟨⟨SubgroupFunctor.range ((fam).p J), ⟨(fam).P J, (fam).p J, ((fam).isCompatible J).parabolic, rfl⟩⟩, hJ⟩

/-- The standard family and canonical proper parabolic give the same mass-one constant term. -/
theorem standardConstantTerm_eq_canonical_block (B : GeneralLinear.BlockShape n)
    (P : ProperRationalParabolic G)
    (hP : P.val.val = GroupScheme.GeneralLinear.blockParabolic (Fin n) RF
      (standardBlockWeight B.cuts)) (f : GroupSchemeFunctions.ContinuousRationalFunctions F G)
    (a : AdelicGroupPoints F G) :
    (fam).constantTerm (idx B) (GroupSchemeFunctions.evaluate F G f) a =
      GroupSchemeFunctions.constantTerm F G (properRationalParabolicRadicals parabolicDynamic hG P)
        (properParabolicQuotientMeasure F G parabolicDynamic hG P) f a := by
  let J := idx B
  have hPJ : P.val.val = SubgroupFunctor.range ((fam).p J) :=
    hP.trans (range_standard_eq_blockParabolic F r B).symm
  have hJ : SubgroupFunctor.range ((fam).p J) ≠ ⊤ := hPJ ▸ P.2
  have hEq : P = properParabolicOfStandardIndex F r J hJ := Subtype.ext (Subtype.ext hPJ)
  let j := (fam).iU J ≫ (fam).p J
  have hrad : properRationalParabolicRadicals parabolicDynamic hG P = SubgroupFunctor.range j := by
    rw [hEq]
    exact properRationalParabolicRadicals_eq parabolicDynamic hG ((fam).isCompatible J).parabolic hJ
      ((fam).isUnipotentRadical J).isGeometricUnipotentRadical.isUnipotentRadical
  let : IsClosedImmersion j.hom.hom.left := inferInstanceAs
    (IsClosedImmersion ((fam).iU J ≫ (fam).p J).hom.hom.left)
  have hcompare (U : SubgroupFunctor G)
      (hU : IsClosed (AdelicSubgroupPoints.adelicPoints F G U : Set (AdelicGroupPoints F G)))
      (h : U = SubgroupFunctor.range j) :
      letI := hU
      AdelicSubgroupPoints.normalizedConstantTerm F G U f a =
        subgroupConstantTerm F j (GroupSchemeFunctions.evaluate F G f) a := by
    subst U
    exact AdelicSubgroupPoints.normalizedConstantTerm_range_eq_subgroupConstantTerm F G j f a
  exact (hcompare _ (isClosed_properRationalParabolicRadicalAdelicPoints F G parabolicDynamic hG P)
    hrad).symm

/-- Strict refinement periods of a canonical L² class determine relative cuspidality of its
continuous representative's block constant term. -/
def GeneralLinearBlockPeriodCuspidalAlongStatement : Prop :=
  ∀ (y : Lp ℂ 2 (canonicalMeasure F G)) (B : GeneralLinear.BlockShape n) (f : C(Q, ℂ)),
    (((canonicalL2Equiv F G).symm y : Q → ℂ) =ᵐ[μQ] f) →
    (∀ C : GeneralLinear.BlockShape n, B.cuts ⊂ C.cuts →
      HasVanishingStandardBlockL2ConstantTerm F r y C) →
    (fam).IsCuspidalAlong (idx B) ((fam).constantTerm (idx B)
      (GroupSchemeFunctions.evaluate F G (positiveQuotientContinuousPullback F G T i f)))

theorem generalLinearBlockPeriodCuspidalAlong : GeneralLinearBlockPeriodCuspidalAlongStatement F r := by
  intro y B f hf hRef C hC
  rw [(fam).constantTerm_constantTerm_of_le hC.le (positiveQuotientContinuousPullback F G T i f)]
  obtain ⟨D, rfl⟩ := GeneralLinearStandardFamily.exists_blockIndex_eq F n C
  have hD : SubgroupFunctor.range ((fam).p (idx D)) ≠ ⊤ := by
    intro hTop
    apply (not_le_of_gt hC)
    apply ((fam).le_iff_range_le (idx B) (idx D)).mpr
    rw [hTop]
    exact fun _ _ _ => trivial
  let P := properParabolicOfStandardIndex F r (idx D) hD
  have hP : P.val.val = GroupScheme.GeneralLinear.blockParabolic (Fin n) RF
      (standardBlockWeight D.cuts) := range_standard_eq_blockParabolic F r D
  have hv := hRef D (cuts_ssubset_of_blockIndex_lt F r hC) P hP
  let hs := isSplitComponent_canonicalComponent F G
  let hi := canonical_characterRestrict_injective F G centralSplitTorusCharacter hG
  let := canonical_finiteIndex F G hG
  obtain ⟨I, hI, ⟨e⟩⟩ := hs.isCentralSplitTorus.isSplitSubtorus.1
  let := Fintype.ofFinite I
  funext a
  rw [standardConstantTerm_eq_canonical_block F r D P hP]
  exact constantTerm_eq_zero_of_properParabolicPositivePeriod_ae_zero F G parabolicDynamic hG T i
    hi I e hs.1.2 P f _ hf hv a

end Langlands.Automorphic.DiscreteHeckeIsolation
