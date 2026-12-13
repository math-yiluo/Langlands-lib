import Langlands.BaseChange.Unitary.RationalBorelRootCoordinates
import Langlands.GroupScheme.Rational.GenericMinimalParabolicProof
import Langlands.GroupScheme.Rational.EndpointReductions
import Langlands.GroupScheme.Rational.RelativeTitsNondegeneracy
import Langlands.GroupScheme.Rational.ReductiveParabolicContraction
import Langlands.GroupScheme.Rational.AffineGeometricUnipotentRadical
import Langlands.GroupScheme.Dynamic.LocalContainment
import Langlands.GroupScheme.Dynamic.ConnectedProof
import Langlands.GroupScheme.Rational.RootSignParabolicLie

/-! # The unipotent radicals of the rational Borel pair -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.BaseChange.Unitary.PrincipalSeries.RationalRootModel

universe u

variable {k G : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k] [Group G] [TopologicalSpace G]
  {B : BorelData G} {T : TorusCoordinates B} {R : RootData T}
  {M : RationalBorelModel k B} (D : RationalRootModel M R)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

private local instance : IsAffineHom M.group.X.hom := M.reductive.isAffineHom
private local instance : Smooth M.group.X.hom := M.reductive.smooth

variable (ν : cocharacterLattice D.split) (hν : IsGenericCocharacter D.splitInclusion ν)
  (hP : (Dynamic.parabolic (CommGroupScheme.groupHom ν ≫ D.splitInclusion)).IsRepresentedBy
    M.borelMap)

include hP in
/-- The given positive radical contracts under the presenting cocharacter. -/
theorem represents_unipotent :
    (Dynamic.unipotent (CommGroupScheme.groupHom ν ≫ D.splitInclusion)).IsRepresentedBy
      (M.radicalMap ≫ M.borelMap) := by
  have hr := M.isRadical.isGeometricUnipotentRadical.isUnipotentRadical
  let : IsClosedImmersion M.radicalMap.hom.hom.left := hr.isClosedSubgroup
  let : Mono M.radicalMap.hom.hom := Over.mono_of_mono_left _
  let : Mono M.borelMap.hom.hom := hP.1
  refine ⟨?_, Dynamic.range_comp_radical_eq_unipotent_of_reductive M.reductive _ _ hP _ hr⟩
  rw [Grp.comp_hom_hom]
  infer_instance

include hν hP in
/-- The opposite Borel is the minimal parabolic presented by the negative cocharacter. -/
theorem represents_opposite_parabolic :
    (Dynamic.parabolic (CommGroupScheme.groupHom (-ν) ≫ D.splitInclusion)).IsRepresentedBy
      D.oppositeMap := by
  let j := D.splitToTorus ≫ D.torusToOpposite
  have hj : j ≫ D.oppositeMap = D.splitInclusion := by
    simp only [j, splitInclusion, borelSplitInclusion, Category.assoc, D.torus_eq]
  have hb := D.isOppositePair.1
  let : Smooth D.oppositeBorel.X.hom := hb.1.smooth
  let : ConnectedSpace D.oppositeBorel.X.left := hb.1.connectedSpace
  let : IsClosedImmersion D.oppositeMap.hom.hom.left := hb.1.isClosedSubgroup
  let : IsAffineHom D.oppositeBorel.X.hom := D.opposite_affine
  have hneg : IsGenericCocharacter D.splitInclusion (-ν) := by
    intro α hα
    rw [map_neg, neg_ne_zero]
    exact hν α hα
  have hmin := genericMinimalParabolic k M.group M.reductive D.split D.splitInclusion
    D.isMaximalSplitTorus_splitInclusion (-ν) hneg
  refine ⟨Over.mono_of_mono_left _, hmin.2 _ ⟨_, _, hb.isParabolicSubgroup, rfl⟩ ?_⟩
  rw [← hj, ← Category.assoc]
  apply Dynamic.range_le_parabolic_comp_of_top
  refine le_antisymm (fun _ _ _ => Subgroup.mem_top _) ?_
  rw [← Dynamic.parabolic_trivialCocharacter,
    ← groupHom_zero_comp_eq_trivialCocharacter j]
  apply (RelativeRoot.parabolic_le_iff_nonnegative_rootSupport dynamicConnected
    D.isSplitTorus_split j 0 (-ν)).mpr
  intro α hα _
  have hh := ((D.mem_borelSplitRoots_iff ν hν hP (-α)).mp
    ((D.oppositeRoots α).mp hα)).2
  rw [map_neg, LinearMap.neg_apply] at hh
  rw [map_neg]
  exact hh.le

include hν hP in
/-- The radical supplied with the opposite Borel represents the opposite contracting group. -/
theorem represents_opposite_unipotent :
    (Dynamic.unipotent (Dynamic.oppositeCocharacter
      (CommGroupScheme.groupHom ν ≫ D.splitInclusion))).IsRepresentedBy
        (D.oppositeRadicalMap ≫ D.oppositeMap) := by
  rw [← groupHom_neg_comp_eq_oppositeCocharacter]
  have hQ := D.represents_opposite_parabolic ν hν hP
  let : IsAffineHom D.oppositeBorel.X.hom := D.opposite_affine
  have hr := D.isOppositeRadical.isGeometricUnipotentRadical.isUnipotentRadical
  let : IsClosedImmersion D.oppositeRadicalMap.hom.hom.left := hr.isClosedSubgroup
  let : Mono D.oppositeRadicalMap.hom.hom := Over.mono_of_mono_left _
  let : Mono D.oppositeMap.hom.hom := hQ.1
  refine ⟨?_, Dynamic.range_comp_radical_eq_unipotent_of_reductive M.reductive _ _ hQ _ hr⟩
  rw [Grp.comp_hom_hom]
  infer_instance

end Langlands.BaseChange.Unitary.PrincipalSeries.RationalRootModel
