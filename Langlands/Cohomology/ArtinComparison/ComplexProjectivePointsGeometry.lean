import Langlands.AlgebraicGeometry.PointTopology.HProjectivePointCompactness
import Langlands.AlgebraicGeometry.PointTopology.SchemeHausdorffProofs
import Langlands.AlgebraicGeometry.ProjectiveSpace.SmoothGeometricallyConnected
import Langlands.Cohomology.ArtinComparison.ComplexPointAnalytification
import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceModuleDirectImageComparison
import StacksFrontier.AlgebraicGeometry.ProjModelStructureMap.CoefficientBaseChangeCartesian

/-! # Smoothness and point topology of complex projective space -/

open AlgebraicGeometry CategoryTheory
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Cohomology.ArtinComparison

/-- Complex projective `n`-space is smooth of dimension `n` and its analytic points
are compact and Hausdorff. -/
def ComplexProjectivePointsGeometryStatement : Prop :=
  ∀ n : ℕ, SmoothOfRelativeDimension n (complexProjectiveSpace n complexBasePoint).hom ∧
    CompactSpace (complexPoints (complexProjectiveSpace n complexBasePoint)) ∧
    T2Space (complexPoints (complexProjectiveSpace n complexBasePoint))

set_option backward.isDefEq.respectTransparency false in
theorem complexProjectivePointsGeometry : ComplexProjectivePointsGeometryStatement := by
  intro n
  let P := complexProjectiveSpace n complexBasePoint
  let e : Langlands.AlgebraicGeometry.ProjectiveSpace ℂ n ≅ P.left :=
    Stacks.ProjectiveCohomology.projModelIso ℂ n
  have he : e.hom ≫ P.hom = Langlands.AlgebraicGeometry.projectiveSpaceToSpec ℂ n := by
    rw [show P.hom = projectiveSpaceOver n complexBasePoint.left ↘ complexBasePoint.left by
      simp [P, complexProjectiveSpace]]
    exact Stacks.ProjectiveCohomology.projModelIso_hom_structureMorphism ℂ n
  have hp : Langlands.AlgebraicGeometry.IsHProjective P.hom :=
    ⟨n, e.inv, inferInstance, by rw [← he, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]⟩
  have hsep : IsSeparated P.hom := by
    rw [← MorphismProperty.cancel_left_of_respectsIso @IsSeparated e.hom P.hom, he]
    infer_instance
  refine ⟨?_, compactSpace_schemePointTopology_of_isHProjective ℂ ℂ P hp,
    t2Space_schemePointTopology ℂ ℂ P⟩
  have : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension.{0} n) :=
    smoothOfRelativeDimension_isStableUnderBaseChange n
  change SmoothOfRelativeDimension n P.hom
  rw [← MorphismProperty.cancel_left_of_respectsIso (@SmoothOfRelativeDimension.{0} n) e.hom P.hom,
    he]
  infer_instance

end Langlands.Cohomology.ArtinComparison
