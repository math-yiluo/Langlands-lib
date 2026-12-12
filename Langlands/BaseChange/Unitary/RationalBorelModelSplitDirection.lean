import Langlands.BaseChange.Unitary.RationalBorelModelAdjointPoints
import Langlands.GroupScheme.Rational.BorelCocharacterConjugacy
import Langlands.GroupScheme.Rational.MaximalSplitTorusSubgroup
import Langlands.GroupScheme.Rational.RelativeRootStandardCocharacter
import Langlands.GroupScheme.Rational.RelativeRootSystemProof
import Langlands.GroupScheme.Rational.SubgroupRelativeRootComparison

/-! # A split cocharacter for the adjoint Borel and its opposite -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.GroupScheme.RelativeRoot
open scoped CategoryTheory.MonObj ValuativeRel

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

namespace Langlands.BaseChange.Unitary.PrincipalSeries.RationalBorelModel.IntegralAdjointPair

universe u

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k]
  {G : Type u} [Group G] [TopologicalSpace G] {B : BorelData G}
  {M : RationalBorelModel k B} {D : M.IntegralAdjointPair}
  (C : D.OppositeDirection)

private local instance : IsAffineHom D.genericGroup.X.hom := D.genericReductive.isAffineHom
private local instance : IsAffine D.genericGroup.X.left := isAffine_of_isAffineHom D.genericGroup.X.hom
private local instance : Smooth D.genericGroup.X.hom := D.genericReductive.smooth
private local instance : IsAffineHom D.genericBorel.X.hom := D.genericBorelAffine
private local instance : IsAffineHom C.oppositeBorel.X.hom := C.oppositeAffine

namespace OppositeDirection

/-- A maximal split torus and a lift to it of the Borel cocharacter. -/
structure SplitDirection where
  split : FieldCommGroup k
  splitToTorus : split.toGrp ⟶ D.genericTorus.toGrp
  maximalSplit : IsMaximalSplitTorus (splitToTorus ≫ D.genericTorusToBorel ≫ D.genericBorelMap)
  direction : cocharacterLattice split
  comp_eq : CommGroupScheme.groupHom direction ≫ splitToTorus ≫
    D.genericTorusToBorel ≫ D.genericBorelMap =
      CommGroupScheme.groupHom C.direction ≫ D.genericTorusToBorel ≫ D.genericBorelMap

/-- A maximal split torus containing the Borel cocharacter lies in its
centralizer, which is the given maximal torus. -/
def splitDirection : C.SplitDirection := Classical.choice (show Nonempty C.SplitDirection from by
  let t := D.genericTorusToBorel ≫ D.genericBorelMap
  obtain ⟨S, a, ν, ha, hν⟩ :=
    cocharacterMaximalSplitTorus k D.genericGroup (CommGroupScheme.groupHom C.direction ≫ t)
  have hle : SubgroupFunctor.range a ≤ SubgroupFunctor.range t := by
    rw [← C.centralizer, ← hν]
    exact range_le_centralizer_groupHom_comp a ν
  let q := ha.isSplitSubtorus.factorInClosedSubgroup D.genericBorelPair.2.2.1 hle
  have hqa : q.val ≫ t = a := q.property.2
  exact ⟨⟨S, q.val, hqa.symm ▸ ha, ν, by rw [hqa]; exact hν⟩⟩)

namespace SplitDirection

variable {C} (s : C.SplitDirection)

abbrev ambient : s.split.toGrp ⟶ D.genericGroup :=
  s.splitToTorus ≫ D.genericTorusToBorel ≫ D.genericBorelMap

theorem maximalSplitInTorus : IsMaximalSplitTorus s.splitToTorus :=
  s.maximalSplit.of_comp D.genericBorelPair.2.2.1

theorem centralizer_eq :
    torusCentralizer s.ambient = SubgroupFunctor.range (D.genericTorusToBorel ≫ D.genericBorelMap) := by
  apply le_antisymm
  · have h := torusCentralizer_le_dynamicCentralizer s.ambient
      (CommGroupScheme.groupHom s.direction)
    rwa [s.comp_eq, C.centralizer] at h
  · exact range_le_torusCentralizer_of_factor s.ambient
      (D.genericTorusToBorel ≫ D.genericBorelMap) s.splitToTorus rfl

theorem generic : IsGenericCocharacter s.ambient s.direction :=
  RationalCocharacter.isGenericCocharacter_of_centralizer_eq_torusCentralizer
    s.maximalSplit.1.1 s.ambient s.direction
    (by rw [s.comp_eq, C.centralizer, s.centralizer_eq])

theorem borelRep :
    (Dynamic.parabolic (CommGroupScheme.groupHom s.direction ≫ s.ambient)).IsRepresentedBy
      D.genericBorelMap := by
  rw [s.comp_eq]
  exact C.borel

theorem positiveRoots :
    relativeRoots (s.splitToTorus ≫ D.genericTorusToBorel) =
      positiveRelativeRoots s.ambient s.direction :=
  relativeRoots_parabolicRepresentative_of_generic _ _ s.maximalSplit.1.1 _ _ s.borelRep
    (Category.assoc _ _ _) s.generic

theorem oppositePositives :
    relativeRoots (s.splitToTorus ≫ C.torusToOpposite) =
      positiveRelativeRoots s.ambient (-s.direction) := by
  have hν : IsGenericCocharacter s.ambient (-s.direction) := by
    intro α hα
    simpa only [map_neg, neg_ne_zero] using s.generic α hα
  have hopp : CommGroupScheme.groupHom (-s.direction) ≫ s.ambient = C.oppositeCocharacter := by
    rw [groupHom_neg_comp_eq_oppositeCocharacter, s.comp_eq, oppositeCocharacter,
      groupHom_neg_comp_eq_oppositeCocharacter]
  refine relativeRoots_parabolicRepresentative_of_generic _ C.oppositeMap
    s.maximalSplit.1.1 _ _ ?_ ?_ hν
  · rw [hopp]
    exact Dynamic.Affine.isRepresentedBy_parabolicHom _
  · simp only [Category.assoc, C.torusToOpposite_comp]

theorem oppositeRoots (α : characterLattice s.split) :
    α ∈ relativeRoots (s.splitToTorus ≫ C.torusToOpposite) ↔
      -α ∈ relativeRoots (s.splitToTorus ≫ D.genericTorusToBorel) := by
  let := s.maximalSplit.1.mono
  have hR := relativeRootSystem k D.genericGroup D.genericReductive s.split s.ambient s.maximalSplit
  rw [s.oppositePositives, s.positiveRoots]
  change (α ∈ relativeRoots s.ambient ∧ 0 < latticePairing s.split α (-s.direction)) ↔
    (-α ∈ relativeRoots s.ambient ∧ 0 < latticePairing s.split (-α) s.direction)
  simp only [map_neg, LinearMap.neg_apply]
  exact and_congr_left' ⟨hR.neg_mem_relativeRoots _ s.maximalSplit.1.1, fun h => by
    simpa only [neg_neg] using hR.neg_mem_relativeRoots _ s.maximalSplit.1.1 h⟩

end SplitDirection

end OppositeDirection

end Langlands.BaseChange.Unitary.PrincipalSeries.RationalBorelModel.IntegralAdjointPair
