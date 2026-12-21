import Langlands.Stabilization.Geometric.KGroupCentre
import Langlands.Stabilization.Geometric.OrbitalClasses

/-! # Regular class functions separating central translates of the unipotent set -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric

/-- Two central points of one component with distinct images modulo the common central
torus are separated by a continuous regular class function. The function is invariant
under the torus and constant on each central translate of the unipotent set. -/
def CentralClassSeparationStatement (K : Type u) [Field K] [CharZero K]
    [TopologicalSpace K] [IsTopologicalRing K]
    (M : MultipleGroup K) (C : Centre M) (T : CentralTorus M) (i : M.Index)
    (z y : rationalPoints C.Z.toGrp)
    (_hzy : ∀ t : rationalPoints T.Z.toGrp,
      C.onPoints i y ≠ rationalPoints.map (T.embed i) t * C.onPoints i z) : Prop :=
  ∃ (n : ℕ) (σ : MatrixRepresentation (M.component i).G (Fin n))
    (B : Matrix (Fin n) (Fin n) K),
    let φ : (M.component i).points → K :=
      fun x => (B * (σ.rationalMatrix x : Matrix (Fin n) (Fin n) K)).trace
    φ (C.onPoints i z) ≠ φ (C.onPoints i y) ∧
    (∀ h x : (M.component i).points, φ (h * x * h⁻¹) = φ x) ∧
    (∀ (t : rationalPoints T.Z.toGrp) (x : (M.component i).points),
      φ (rationalPoints.map (T.embed i) t * x) = φ x) ∧
    (∀ (c : rationalPoints C.Z.toGrp) (u : (M.component i).points),
      (M.component i).Unipotent u → φ (C.onPoints i c * u) = φ (C.onPoints i c)) ∧
    (letI := (M.component i).pointTopology; Continuous φ)

end Langlands.Stabilization.Geometric
