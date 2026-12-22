import Langlands.GroupScheme.Rational.MatrixEntryBoundedCompactness
import Langlands.Cohomology.ArtinComparison.ConnectedComplexPoints

/-! # Connectedness of matrix images of complex points -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Elliptic.DualModelConstruction

variable {G : GroupScheme (Spec (CommRingCat.of ℂ))} {N : ℕ}

/-- The matrices of complex points form a continuous image of the classical point space. -/
theorem continuous_rationalMatrix [IsAffine G.X.left] (ρ : MatrixRepresentation G (Fin N)) :
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology ℂ G.X
    Continuous ρ.rationalMatrix := by
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology ℂ G.X
  let H := GeneralLinear.groupScheme (Fin N) (CommRingCat.of ℂ)
  let : IsAffine H.X.left := GeneralLinear.isAffine_groupScheme (Fin N) (CommRingCat.of ℂ)
  let : TopologicalSpace (rationalPoints H) := rationalPointTopology ℂ H.X
  let : TopologicalSpace (H.affinePoints (CommAlgCat.of (CommRingCat.of ℂ) ℂ)) :=
    H.affinePointsTopologicalSpace _
  let e := (rationalPointsAffineHomeomorph H).trans
    (GeneralLinear.affinePointsHomeomorph (Fin N) (CommRingCat.of ℂ)
      (CommAlgCat.of (CommRingCat.of ℂ) ℂ)).toHomeomorph
  have he := e.continuous.comp (continuous_rationalPointMap ℂ ρ.hom.hom)
  convert he using 1
  funext g
  exact MatrixRepresentation.rationalMatrix_eq_pointHomeomorph ρ g

/-- For a smooth connected affine complex group, the matrices of its complex points form a
connected subset of `GL_N(ℂ)` in the classical topology. -/
theorem isConnected_range_rationalMatrix [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [Smooth G.X.hom] [ConnectedSpace G.X.left] (ρ : MatrixRepresentation G (Fin N)) :
    IsConnected (Set.range ρ.rationalMatrix) := by
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology ℂ G.X
  have h1 : @ConnectedSpace (RingPoint ℂ G.X ℂ) (schemePointTopology ℂ G.X ℂ) :=
    Cohomology.ArtinComparison.connectedSpace_complexPoints_of_smooth G.X
  rw [schemePointTopology_eq_affine] at h1
  have : ConnectedSpace (rationalPoints G) :=
    (rationalPointHomeomorph ℂ G.X).connectedSpace_iff.mpr h1
  exact isConnected_range (continuous_rationalMatrix ρ)

end Langlands.Stabilization.Elliptic.DualModelConstruction
