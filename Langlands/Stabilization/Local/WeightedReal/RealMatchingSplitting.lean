import Langlands.Stabilization.Local.WeightedReal.RealCharacterExtension

/-! # Splitting a real matching image over derived cosets -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.Endoscopy
open SimultaneousTransfer Transfer.Archimedean
open scoped CategoryTheory.MonObj Manifold ContDiff
  SimultaneousTransfer.PointInstances Transfer.Archimedean

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

set_option maxHeartbeats 1800000 in
/-- Separation of geometric forms by matched tests suffices to pass character
splitting from an auxiliary subspace to its matching image in an inner chart.
This is the transfer step of the character argument in MW V.2.1 (6), (8). -/
def RealMatchingSplittingStatement : Prop :=
  ∀ (h : Transfer.Archimedean.OrbitalStatement.{0})
    (X : SmoothGroup ℝ) (Y : SmoothTarget ℝ) (N : NormData X.α Y.θ)
    (D : SourceData X.α) (b : N.Pairs Y.E → ℂˣ),
    let E := auxiliarySource Y.S
    let A := realArchOrbital X.V D h
    let B := realArchOrbital Y.J.V E h
    let I := realMatchingImage h X Y N D b
    ((∀ f : X.tests, ∃ g : Y.tests, Matches N D Y.S b f g) → I ⊥ = ⊥) ∧
    (I ⊥ = ⊥ ↔ ∀ ξ ∈ realGeom X.V D h,
      (∀ (f : X.tests) (g : Y.tests), Matches N D Y.S b f g → ξ (A.proj f) = 0) → ξ = 0) ∧
    (I ⊥ = ⊥ → GeometricallyInner X.α →
      ∀ (H J : GroupScheme (Spec (CommRingCat.of ℝ))) (d : H ⟶ X.G) (j : J ⟶ Y.J.G),
        IsDerivedSubgroup d → IsDerivedSubgroup j →
        ∀ M : Submodule ℂ (B.Q →L[ℂ] ℂ), M ≤ realGeom Y.J.V E h →
          M ≤ ⨆ y, M ⊓ characterFibre Y.J.V E h (rationalPoints.map j).range y →
          I M ≤ ⨆ x, I M ⊓ characterFibre X.V D h (rationalPoints.map d).range x)

#check RealMatchingSplittingStatement

end Langlands.Stabilization.Local.WeightedReal
