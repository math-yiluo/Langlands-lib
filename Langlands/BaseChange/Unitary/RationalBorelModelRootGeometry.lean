import Langlands.BaseChange.Unitary.RationalBorelModelWeyl
import Langlands.GroupScheme.Dynamic.CentralizerWeightSpace
import Langlands.GroupScheme.Rational.RootReflectionExistenceProof
import Langlands.GroupScheme.Rational.MaximalSplitRankOneRelation
import Langlands.GroupScheme.Rational.RelativeRootMultiples

/-! # Positive roots and reflections of the adjoint Borel model -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.GroupScheme.RelativeRoot
open Langlands.GroupScheme.RealTorusSpace Langlands.Group.RelativeWeyl
open scoped CategoryTheory.MonObj ValuativeRel

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 120000

namespace Langlands.BaseChange.Unitary.PrincipalSeries.RationalBorelModel.IntegralAdjointPair

universe u

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k]
  {G : Type u} [Group G] [TopologicalSpace G] {B : BorelData G}
  {M : RationalBorelModel k B} {D : M.IntegralAdjointPair}
  {C : D.OppositeDirection} (s : C.SplitDirection)

private local instance : IsAffineHom D.genericGroup.X.hom := D.genericReductive.isAffineHom
private local instance : IsAffineHom D.genericBorel.X.hom := D.genericBorelAffine
private local instance : Smooth D.genericGroup.X.hom := D.genericReductive.smooth
private local instance : Mono s.ambient.hom.hom.left := s.maximalSplit.1.mono

namespace OppositeDirection.SplitDirection

/-- The Borel weights are the positive ambient roots for the chosen cocharacter. -/
theorem mem_borelRoots_iff (a : characterLattice s.split) :
    a ∈ relativeRoots (s.splitToTorus ≫ D.genericTorusToBorel) ↔
      a ∈ relativeRoots s.ambient ∧ 0 < latticePairing s.split a s.direction := by
  rw [s.positiveRoots]
  rfl

/-- Doubling a positive root preserves its sign. -/
theorem double_mem_borelRoots_iff {a : characterLattice s.split}
    (ha : a ∈ relativeRoots (s.splitToTorus ≫ D.genericTorusToBorel)) :
    (2 : ℕ) • a ∈ relativeRoots (s.splitToTorus ≫ D.genericTorusToBorel) ↔
      (2 : ℕ) • a ∈ relativeRoots s.ambient := by
  have hpos := ((s.mem_borelRoots_iff a).mp ha).2
  rw [s.mem_borelRoots_iff]
  simp only [two_nsmul, map_add, LinearMap.add_apply]
  exact and_iff_left (by omega)

/-- On each nonnegative weight the Borel Lie algebra has the full ambient weight space. -/
theorem finrank_weightSpace_borel (a : characterLattice s.split)
    (ha : 0 ≤ latticePairing s.split a s.direction) :
    Module.finrank k (weightSpace (s.splitToTorus ≫ D.genericTorusToBorel) a) =
      Module.finrank k (weightSpace s.ambient a) := by
  let : Mono D.genericBorelMap.hom.hom := s.borelRep.1
  refine (Lie.weightSpaceEquivOfLeRange D.genericBorelMap
    (s.splitToTorus ≫ D.genericTorusToBorel) a ?_).finrank_eq
  rw [Category.assoc, ← tangentSubmodule_range, s.borelRep.2,
    tangentSubmodule_parabolic_eq_semigroupWeightSpan s.maximalSplit.1.1,
    ← actionWeightSpace_conjugation]
  exact le_iSup (fun b : nonnegativeSemigroup s.direction =>
    actionWeightSpace (AutomorphicAction.conjugation s.ambient) b.val) ⟨a, ha⟩

/-- Every Borel root has a positive Lie multiplicity. -/
theorem positive_finrank_weightSpace_borel (a : characterLattice s.split)
    (ha : a ∈ relativeRoots (s.splitToTorus ≫ D.genericTorusToBorel)) :
    0 < Module.finrank k (weightSpace (s.splitToTorus ≫ D.genericTorusToBorel) a) := by
  obtain ⟨hroot, hpos⟩ := (s.mem_borelRoots_iff a).mp ha
  rw [s.finrank_weightSpace_borel a hpos.le]
  have : Nontrivial (weightSpace s.ambient a) :=
    Submodule.nontrivial_iff_ne_bot.mpr (mem_relativeRoots.mp hroot).2
  exact Module.finrank_pos

/-- Positive ambient roots with no double in the ambient root system. -/
def nonmultipliablePositiveRoots : Set (characterLattice s.split) :=
  {a | a ∈ positiveRelativeRoots s.ambient s.direction ∧
    (2 : ℕ) • a ∉ relativeRoots s.ambient}

instance : Finite s.nonmultipliablePositiveRoots := by
  have hR := relativeRootSystem k D.genericGroup D.genericReductive s.split s.ambient s.maximalSplit
  exact ((hR.finite_positiveRelativeRoots s.ambient s.maximalSplit.1.1 s.direction).subset
    (show s.nonmultipliablePositiveRoots ⊆ _ from fun _ ha => ha.1)).to_subtype

/-- An enumeration of the positive nonmultipliable roots. -/
def rootIndex : Fin (Nat.card s.nonmultipliablePositiveRoots) ≃ s.nonmultipliablePositiveRoots :=
  (Finite.equivFin _).symm

/-- The double of a multipliable positive root is a nonmultipliable positive root. -/
theorem double_mem_nonmultipliablePositiveRoots {a : characterLattice s.split}
    (ha : a ∈ relativeRoots (s.splitToTorus ≫ D.genericTorusToBorel))
    (h2a : (2 : ℕ) • a ∈ relativeRoots (s.splitToTorus ≫ D.genericTorusToBorel)) :
    (2 : ℕ) • a ∈ s.nonmultipliablePositiveRoots := by
  have hR := relativeRootSystem k D.genericGroup D.genericReductive s.split s.ambient s.maximalSplit
  refine ⟨s.positiveRoots ▸ h2a, ?_⟩
  rw [smul_smul]
  exact hR.nsmul_not_mem_of_three_le ((s.mem_borelRoots_iff a).mp ha).1 (by decide)

/-- Each positive root either belongs to the enumeration or has its double there. -/
theorem mem_nonmultipliablePositiveRoots_or_double {a : characterLattice s.split}
    (ha : a ∈ relativeRoots (s.splitToTorus ≫ D.genericTorusToBorel)) :
    a ∈ s.nonmultipliablePositiveRoots ∨ (2 : ℕ) • a ∈ s.nonmultipliablePositiveRoots := by
  classical
  by_cases h : (2 : ℕ) • a ∈ relativeRoots s.ambient
  · exact Or.inr (s.double_mem_nonmultipliablePositiveRoots ha
      ((s.double_mem_borelRoots_iff ha).mpr h))
  · exact Or.inl ⟨s.positiveRoots ▸ ha, h⟩

/-- Every ambient nonmultipliable root is positive or the negative of a positive root. -/
theorem mem_nonmultipliablePositiveRoots_or_neg {a : characterLattice s.split}
    (ha : a ∈ relativeRoots s.ambient) (h2a : (2 : ℕ) • a ∉ relativeRoots s.ambient) :
    a ∈ s.nonmultipliablePositiveRoots ∨ -a ∈ s.nonmultipliablePositiveRoots := by
  have hR := relativeRootSystem k D.genericGroup D.genericReductive s.split s.ambient s.maximalSplit
  rcases lt_or_gt_of_ne (s.generic a ha) with hneg | hpos
  · refine Or.inr ⟨⟨hR.neg_mem_relativeRoots _ s.maximalSplit.1.1 ha, ?_⟩, ?_⟩
    · simpa only [map_neg, LinearMap.neg_apply, neg_pos] using hneg
    · rw [smul_neg]
      intro hn
      apply h2a
      simpa only [neg_neg] using hR.neg_mem_relativeRoots _ s.maximalSplit.1.1 hn
  · exact Or.inl ⟨⟨ha, hpos⟩, h2a⟩

/-- Integral coroots and rational reflection representatives in the adjoint model. -/
def reflections : RelativeRootReflectionData s.ambient :=
  Classical.choose (relativeRootReflectionExistence k D.genericGroup D.genericReductive
    s.split s.ambient s.maximalSplit)

/-- The reflection representative acts on cocharacters by the integral reflection formula. -/
theorem cocharacter_reflection (a : relativeRoots s.ambient) (ν : cocharacterLattice s.split) :
    relativeWeylCocharacterAction s.ambient
        (QuotientGroup.mk (s.reflections.representative a)) ν =
      ν - latticePairing s.split a.val ν • s.reflections.coroot a := by
  let σ := normalizingAut s.ambient (s.reflections.representative a)
  let ρ := latticeReflectionIso a.val (s.reflections.coroot a) (s.reflections.pair_self a)
  have hinv : σ.inv = ρ.inv := s.maximalSplit.1.1.hom_ext_characters fun χ => by
    change weylAction s.ambient (s.reflections.representative a) χ = characterAut ρ χ
    rw [s.reflections.action, characterAut_latticeReflectionIso]
  have hσ : σ = ρ := congrArg Iso.symm (show σ.symm = ρ.symm from Iso.ext hinv)
  rw [relativeWeylCocharacterAction_mk]
  change ν ≫ σ.hom = _
  rw [hσ]
  exact MaximalSplitSubgroup.cocharacter_comp_reflection (s.reflections.pair_self a) ν

/-- The quotient acts by permutations of the nonmultipliable ambient roots. -/
theorem weyl_nonmultipliable (w : relativeWeylGroup s.ambient) {a : characterLattice s.split}
    (ha : a ∈ relativeRoots s.ambient) (h2a : (2 : ℕ) • a ∉ relativeRoots s.ambient) :
    relativeWeylCharacterAction s.ambient w a ∈ relativeRoots s.ambient ∧
      (2 : ℕ) • relativeWeylCharacterAction s.ambient w a ∉ relativeRoots s.ambient := by
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
  rw [relativeWeylCharacterAction_mk]
  refine ⟨(weylAction_mem_roots_iff n a).mpr ha, fun h => ?_⟩
  apply h2a
  apply (weylAction_mem_roots_iff n ((2 : ℕ) • a)).mp
  simpa only [relativeRoots_eq_roots, two_nsmul, (weylAction s.ambient n).map_add] using h

end OppositeDirection.SplitDirection

end Langlands.BaseChange.Unitary.PrincipalSeries.RationalBorelModel.IntegralAdjointPair
