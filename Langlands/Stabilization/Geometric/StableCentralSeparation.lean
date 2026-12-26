import Langlands.Stabilization.Geometric.KGroupCentre
import Langlands.Stabilization.Geometric.OrbitalClasses

/-! # Stable class functions separating central translates of the unipotent set -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric

/-- Two central points with distinct images modulo the common central torus in one
component are separated by a function on the tagged rational points of all components.
The function is continuous on each component, takes equal values at geometrically
conjugate points modulo the torus, also across components, and is constant on each
central translate of the unipotent set. -/
def StableCentralSeparationStatement (K : Type u) [Field K] [CharZero K]
    [TopologicalSpace K] [IsTopologicalRing K]
    (M : MultipleGroup K) (C : Centre M) (T : CentralTorus M) (i : M.Index)
    (z y : rationalPoints C.Z.toGrp)
    (_hzy : ∀ t : rationalPoints T.Z.toGrp,
      C.onPoints i y ≠ rationalPoints.map (T.embed i) t * C.onPoints i z) : Prop :=
  ∃ φ : M.points → K,
    φ ⟨i, C.onPoints i z⟩ ≠ φ ⟨i, C.onPoints i y⟩ ∧
    (∀ (x x' : M.points) (t : rationalPoints T.Z.toGrp),
      M.GeometricallyConjugate (i := x.1) (j := x'.1) x.2
        (rationalPoints.map (T.embed x'.1) t * x'.2) → φ x = φ x') ∧
    (∀ (c : rationalPoints C.Z.toGrp) (k : M.Index) (u : (M.component k).points),
      (M.component k).Unipotent u → φ ⟨k, C.onPoints k c * u⟩ = φ ⟨k, C.onPoints k c⟩) ∧
    ∀ k : M.Index, letI := (M.component k).pointTopology; Continuous fun x => φ ⟨k, x⟩

end Langlands.Stabilization.Geometric
