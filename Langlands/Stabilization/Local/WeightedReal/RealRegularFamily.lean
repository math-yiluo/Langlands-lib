import Langlands.GroupScheme.MatrixRepresentationRationalPoints
import Langlands.GroupScheme.Rational.Characters
import Langlands.GroupScheme.Reductive.Basic
import Langlands.AlgebraicGeometry.PointTopology.AffineBoundedness

/-! # Regular function tests for a family of real points -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- Every regular function on the group evaluates in the specified algebra of
parameter functions. This imposes no topology on the parameter set. -/
def RegularIn {G : GroupScheme (Spec (CommRingCat.of ℝ))} [IsAffine G.X.left]
    {X : Type*} (S : Subalgebra ℝ (X → ℝ)) (g : X → rationalPoints G) : Prop :=
  ∀ f : AffineCoordinateRing ℝ G.X, (fun x => rationalPointAlgebraHom ℝ G.X (g x) f) ∈ S

/-- Matrix coefficients and inverse matrix coefficients belong to the algebra,
and for a closed immersion these tests suffice. -/
def RealRegularFamilyStatement {G : GroupScheme (Spec (CommRingCat.of ℝ))}
    [IsAffine G.X.left] {X : Type*} (S : Subalgebra ℝ (X → ℝ)) (g : X → rationalPoints G)
    {n : Type} [Fintype n] [DecidableEq n] (ρ : MatrixRepresentation G n) : Prop :=
  let tests := ∀ i j, (fun x => ρ.rationalMatrix (g x) i j) ∈ S ∧
    (fun x => (ρ.rationalMatrix (g x))⁻¹ i j) ∈ S
  (RegularIn S g → tests) ∧ (IsClosedSubgroup ρ → tests → RegularIn S g)

#check RegularIn
#check RealRegularFamilyStatement

end Langlands.Stabilization.Local.WeightedReal
