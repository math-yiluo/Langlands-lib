import Langlands.Endoscopy.Weighted.FacetPinnedRootBounds
import Langlands.Geometry.Building.PinnedChevalleyTranslation
import Langlands.GroupScheme.Rational.MaximalSplitTorusConjugacyProof

/-! # The split Moy–Prasad Lie filtration in pinned coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard GradedNilpotent
open Langlands.Geometry.Building Langlands.LocalField
open scoped CategoryTheory.MonObj ValuativeRel

universe i x y u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

/-- For each toral position, one translated apartment point and one
conjugation give the coordinate tests at every rational depth. -/
theorem kpSplitChevalleyLattices : KPSplitChevalleyLatticesStatement.{i,x,y,u} := by
  intro D R 𝔅 _ _ l _ _ _ _ G _ hG c v hP
  let Bd := 𝔅.datum l G hG
  let P := Bd.base
  obtain ⟨g, e, he⟩ := (maximalSplitTorusConjugacy l G hG).1 c.p.torus P.S c.p.inclusion P.i
    (c.p.isMaximalTorus.isMaximalSplitTorus c.p.isSplitTorus) P.isMaximalSplitTorus
  let w : characterLattice c.p.torus →+ ℝ :=
    { toFun := fun χ => (v (c.L.weight.symm χ) : ℝ)
      map_zero' := by simp
      map_add' := by intros; simp }
  obtain ⟨hred, pt, idx, hu⟩ :=
    P.exists_pinned_root_coordinates c.p c.model g (CommGroupScheme.isoOfGroupIso e) he w
  have hw (j : R) : w (c.p.rootDatum.root (c.L.index.symm j)) = (v (D.datum.root j) : ℝ) := by
    rw [← c.L.root]
    simp [w]
  refine ⟨pt, g⁻¹, fun s X z => ?_⟩
  rw [inv_inv]
  refine ChevalleyLieCoordinates.bounds_iff_of_rootCoordinates Bd hP c v hred g e he.symm pt
    (idx.injective.comp c.L.index.symm.injective) ?_ s X z
  intro j
  rw [← hw]
  exact hu (c.L.index.symm j)

end Langlands.Endoscopy.Weighted.Facet
