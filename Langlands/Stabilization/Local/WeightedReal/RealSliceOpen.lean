import Langlands.Stabilization.Local.WeightedReal.RealUnipotentGeneric
import Langlands.Endoscopy.SimultaneousTransfer.AlgebraicOrbit

/-! # Real twisted classes meeting a unipotent slice openly -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.GroupScheme Langlands.Endoscopy SimultaneousTransfer
open scoped CategoryTheory.MonObj SimultaneousTransfer.PointInstances Transfer.Archimedean

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- Positive Haar mass in the parameter group detects exactly the nonempty
open intersections and gives relative openness on the saturation. -/
def RealSliceOpenStatement
    {G U : GroupScheme (Spec (CommRingCat.of ℝ))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom U.X.hom] [IsAffine U.X.left]
    [LocallyOfFiniteType U.X.hom] (θ : G ≅ G) (y : rationalPoints G)
    (s : U.X ⟶ G.X) (du : Measure (rationalPoints U)) [du.IsHaarMeasure] : Prop :=
  let B := rationalTwist θ
  let C := Set.range fun g => B.conj g y
  let A := {u : rationalPoints U | u ≫ s ∈ C}
  let h := fun (f : AffineCoordinates.algebra U) u =>
    Unipotent.affinePointHom U (CommAlgCat.of (CommRingCat.of ℝ) ℝ)
      (U.rationalPointsAffineHomeomorph u) f
  IsConnectedReductive G → IsUnipotent U →
  (du A ≠ 0 ↔ A.Nonempty ∧ IsOpen A) ∧
  (du A ≠ 0 ↔ ∀ f, (∀ u ∈ A, h f u = 0) → ∀ u, h f u = 0) ∧
  (du A ≠ 0 → ∃ V : Set (rationalPoints G), IsOpen V ∧ C ⊆ V ∧
    ∀ (u : rationalPoints U) g, B.conj g (u ≫ s) ∈ V → B.conj g (u ≫ s) ∈ C)

#check RealSliceOpenStatement

end Langlands.Stabilization.Local.WeightedReal
