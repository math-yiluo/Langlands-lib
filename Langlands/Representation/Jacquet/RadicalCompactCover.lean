import Langlands.Representation.Jacquet.CompactSubgroupsIn
import Langlands.GroupScheme.Rational.UnipotentCompactProPRange
import Langlands.GroupScheme.Rational.UnipotentCompactSubgroups
import Langlands.GroupScheme.Reductive.UnipotentRadical
import Langlands.GroupScheme.Absolute.Borel

/-! # The compact pro-p cover of a rational unipotent radical -/

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Jacquet

open GroupScheme Cohomology

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G P U : GroupScheme (Spec (CommRingCat.of F))}

/-- The compact subgroups in the rational image of a closed unipotent group of finite
 type form a directed cover by pro-p groups, for the actual residue characteristic. -/
theorem compactCover_of_isUnipotent [IsAffine G.X.left] [LocallyOfFiniteType U.X.hom]
    (j : U ⟶ G) (hj : IsClosedSubgroup j) (hU : IsUnipotent U) :
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
    let N := (rationalPoints.map j).range
    IsDirectedCover N (fun K : CompactSubgroupIn N => K.val) ∧
      ∀ K : CompactSubgroupIn N, IsProPSubgroup (ringChar 𝓀[F]) K.val := by
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  exact ⟨isDirectedCover_compactSubgroupIn _
      (exists_isCompact_subgroup_superset_range_of_isUnipotent j hj hU),
    fun K => isProPSubgroup_of_isCompact_le_range_of_isUnipotent j hj hU
      K.val K.property.2 K.property.1⟩

/-- The canonical directed pro-p cover for the rational image of a parabolic radical. -/
theorem compactCover_radical (hG : IsConnectedReductive G) (p : P ⟶ G) (r : U ⟶ P)
    (hp : IsParabolicSubgroup p) (hr : IsUnipotentRadical r) :
    letI : IsAffineHom G.X.hom := hG.isAffineHom
    letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
    let N := (rationalPoints.map (r ≫ p)).range
    IsDirectedCover N (fun K : CompactSubgroupIn N => K.val) ∧
      ∀ K : CompactSubgroupIn N, IsProPSubgroup (ringChar 𝓀[F]) K.val := by
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : Smooth U.X.hom := hr.smooth
  exact compactCover_of_isUnipotent (r ≫ p) (hr.isClosedSubgroup.comp hp.isClosedSubgroup)
    hr.isUnipotent

end Langlands.Jacquet
