import Langlands.Stabilization.Local.WeightedReal.RealMatchingImage

/-! # Extending the characters of real derived cosets -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.Endoscopy
open SimultaneousTransfer Transfer.Archimedean
open scoped CategoryTheory.MonObj Manifold ContDiff
  SimultaneousTransfer.PointInstances Transfer.Archimedean

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

set_option maxHeartbeats 1800000 in
/-- In an inner chart the geometric multipliers are exactly the continuous
characters of derived cosets. This identifies the invariance condition in
the finite expansion criterion of MW V.2.1 (6). -/
def RealCharacterExtensionStatement : Prop :=
  ∀ (X : SmoothGroup ℝ) (H : GroupScheme (Spec (CommRingCat.of ℝ))) (d : H ⟶ X.G),
    IsConnectedReductive X.G → IsDerivedSubgroup d → GeometricallyInner X.α →
    let N := (rationalPoints.map d).range
    (∀ χ : rationalPoints X.G →* ℂˣ,
      IsGeometricMultiplier X.α χ ↔
        Continuous χ ∧ ∀ x y, y ∈ leftFibre N x → χ y = χ x) ∧
    ∀ (h : Transfer.Archimedean.OrbitalStatement.{0}) (D : SourceData X.α)
      (M : Submodule ℂ ((realArchOrbital X.V D h).Q →L[ℂ] ℂ)),
      (M ≤ ⨆ x, M ⊓ characterFibre X.V D h N x) ↔
        (∀ δ ∈ M, ∃ s, ExpandsOn X.V X.α N (orbitalPull (realArchOrbital X.V D h) δ) s) ∧
        GeometricMultiplierInvariant h X D M

#check RealCharacterExtensionStatement

end Langlands.Stabilization.Local.WeightedReal
