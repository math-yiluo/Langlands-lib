import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalLeviScheme
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketOppositeIwasawaWeightProof

/-! # The trace spherical function read in a standard Levi chamber -/

noncomputable section

set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

universe u

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj NNReal
open Langlands.Aubert.General Langlands.Aubert.General.RepresentedParabolic
open Langlands.GroupScheme Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz.RationalSemistandard

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom]
  {i : S.toGrp ⟶ G} {hG : IsConnectedReductive G} {q : SemistandardSpectralIndex i}
  {ν ξ : cocharacterLattice S} {J : Set (characterLattice S)}
  {K : OpenSubgroup (rationalPoints G)}

local instance xiChamberModelAffine (m : LeviModel q) : IsAffineHom m.scheme.X.hom :=
  m.reductive.isAffineHom

local instance xiChamberModelFiniteType (m : LeviModel q) : LocallyOfFiniteType m.scheme.X.hom := by
  let := m.reductive.smooth
  infer_instance

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [LocallyOfFiniteType G.X.hom] in
include hG in
private theorem model_minimalParabolic_iff (hi : IsMaximalSplitTorus i)
    (hξ : IsGenericCocharacter i ξ) (m : LeviModel q) (x : rationalPoints m.scheme) :
    x ∈ standardParabolicPoints (semistandardLeviSplitTorus q m.represents) ξ ∅ ↔
      rationalPoints.map m.inclusion x ∈ standardParabolicPoints i ξ ∅ := by
  let iM := semistandardLeviSplitTorus q m.represents
  have hiM := isMaximalSplitTorus_semistandardLeviSplitTorus q m.represents m.closed hi
  have hξM : IsGenericCocharacter iM ξ := fun α hα =>
    hξ α (relativeRoots_subset_of_factor m.represents iM
      (semistandardLeviSplitTorus_comp q m.represents) hα)
  have heq : standardParabolic iM ξ ∅ = (standardParabolic i ξ ∅).comap m.inclusion := by
    rw [standardParabolic_empty_eq_dynamic_of_generic iM ξ m.reductive hiM hξM,
      standardParabolic_empty_eq_dynamic_of_generic i ξ hG hi hξ]
    simpa only [Category.assoc, iM, semistandardLeviSplitTorus_comp] using
      Dynamic.parabolic_eq_comap_of_isClosedSubgroup (CommGroupScheme.groupHom ξ ≫ iM)
        m.inclusion m.closed
  change x ∈ (standardParabolic iM ξ ∅).carrier (Over.mk (𝟙 _)) ↔ _
  rw [heq]
  rfl

include hG in
/-- Presenting the same Levi as standard in another chamber gives its trace spherical function
on the standard point subgroup. The compact factor and the transported modulus agree. -/
theorem exists_rationalLeviXi_eq_literalXi (hi : IsMaximalSplitTorus i)
    (hξ : IsGenericCocharacter i ξ) (hJ : J ⊆ simpleRelativeRoots i ξ)
    (hK : IsCompact (K : Set (rationalPoints G)))
    (s : SemistandardLeviCompactTrace q K ν) (hM : standardLeviPoints i ξ J = levi q) :
    ∃ hMK : IsIwasawaPair ((standardParabolicPoints i ξ ∅).subgroupOf (standardLeviPoints i ξ J))
        (K.toSubgroup.subgroupOf (standardLeviPoints i ξ J)),
      ∀ x : standardLeviPoints i ξ J,
        rationalLeviXi hK hMK x = s.model.literalXi s.isCompact s.iwasawa
          (subgroupCongrContinuous hM x) := by
  let L := standardLeviPoints i ξ J
  let P₀L := (standardParabolicPoints i ξ ∅).subgroupOf L
  let iM := semistandardLeviSplitTorus q s.model.represents
  have hiM := isMaximalSplitTorus_semistandardLeviSplitTorus q s.model.represents s.model.closed hi
  have hξM : IsGenericCocharacter iM ξ := fun α hα =>
    hξ α (relativeRoots_subset_of_factor s.model.represents iM
      (semistandardLeviSplitTorus_comp q s.model.represents) hα)
  have hMKξ := IsIwasawaPair.rationalChangeMinimal s.model.reductive hiM s.generic hξM s.iwasawa
  let e := s.model.pointHomeomorph.trans (subgroupCongrContinuous hM.symm)
  have he (x : rationalPoints s.model.scheme) :
      ((e x : L) : rationalPoints G) = rationalPoints.map s.model.inclusion x :=
    s.model.pointHomeomorph_coe x
  have hP (x : rationalPoints s.model.scheme) :
      x ∈ standardParabolicPoints iM ξ ∅ ↔ e x ∈ P₀L := by
    change _ ↔ ((e x : L) : rationalPoints G) ∈ standardParabolicPoints i ξ ∅
    rw [he x]
    exact model_minimalParabolic_iff (hG := hG) hi hξ s.model x
  have htrace (x : rationalPoints s.model.scheme) :
      x ∈ s.compact.toSubgroup ↔ e x ∈ K.toSubgroup.subgroupOf L := by
    change _ ↔ ((e x : L) : rationalPoints G) ∈ K
    rw [he x]
    exact s.trace x
  have hMK : IsIwasawaPair P₀L (K.toSubgroup.subgroupOf L) := by
    intro x
    obtain ⟨p, hp, k, hk, hx⟩ := hMKξ (e.symm x)
    refine ⟨e p, (hP p).mp hp, e k, (htrace k).mp hk, ?_⟩
    simpa only [ContinuousMulEquiv.apply_symm_apply, map_mul] using congrArg e hx
  let eP := subgroupContinuousMulEquiv e hP
  let : LocallyCompactSpace (standardParabolicPoints iM ξ ∅) :=
    (isClosed_standardParabolicPoints_empty s.model.reductive hiM hξM).locallyCompactSpace
  let : LocallyCompactSpace L := (isClosed_standardLeviPoints i ξ J).locallyCompactSpace
  let : LocallyCompactSpace P₀L :=
    ((isClosed_standardParabolicPoints_empty hG hi hξ).preimage
      (continuous_subtype_val : Continuous (Subtype.val : L → rationalPoints G))).locallyCompactSpace
  let : CompactSpace s.compact.toSubgroup := isCompact_iff_compactSpace.mp s.isCompact
  let : CompactSpace (K.toSubgroup.subgroupOf L) := compactSpace_subgroupOf_standardLevi hK
  have hmod (p : standardParabolicPoints iM ξ ∅) :
      standardLeviMinimalModulusOf i ξ J ⟨e p, (hP p).mp p.2⟩ =
        rationalMinimalModulus iM ξ p := by
    apply Units.ext
    rw [standardLeviMinimalModulusOf_eq_modularCharacter hG hi hξ hJ,
      rationalMinimalModulus_eq_modularCharacter s.model.reductive hiM hξM]
    exact modularCharacter_continuousMulEquiv eP p
  have hXi (y : rationalPoints s.model.scheme) :
      rationalLeviXi hK hMK (e y) = rationalXi s.isCompact hMKξ y :=
    xi_map e (standardLeviMinimalModulusOf_eq_one K.isOpen hK hG hi hξ hJ)
      (fun p hp => (hP p).mp hp) htrace hmod y
  refine ⟨hMK, fun x => ?_⟩
  let y := e.symm x
  have hy : e y = x := e.apply_symm_apply x
  have hy' : s.model.pointHomeomorph y = subgroupCongrContinuous hM x := by
    change s.model.pointHomeomorph (s.model.pointHomeomorph.symm (subgroupCongrContinuous hM x)) = _
    exact s.model.pointHomeomorph.apply_symm_apply _
  calc
    rationalLeviXi hK hMK x = rationalLeviXi hK hMK (e y) := congrArg _ hy.symm
    _ = rationalXi s.isCompact hMKξ y := hXi y
    _ = rationalXi s.isCompact s.iwasawa y := rationalXi_changeMinimal s.model.reductive hiM
      s.generic hξM s.compact.isOpen s.isCompact s.iwasawa hMKξ y
    _ = _ := by rw [← hy', LeviModel.literalXi_pointHomeomorph]

end Langlands.HarishChandraSchwartz.RationalSemistandard
