import Langlands.Stabilization.Local.WeightedReal.RealAdjointFiber
import Langlands.Stabilization.Local.WeightedReal.CentralReduction
import Langlands.Endoscopy.SimultaneousTransfer.Auxiliary

/-! # Closed supports over finitely many real derived cosets -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.Endoscopy
open SimultaneousTransfer GeometricTransfer Transfer.Archimedean
open scoped CategoryTheory.MonObj Manifold ContDiff Topology
  SimultaneousTransfer.PointInstances Transfer.Archimedean

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

set_option maxHeartbeats 800000 in
/-- Reduction of the support step of MW V.2.1 (6), p. 497, to the real
adjoint fibre theorem on the semisimple derived group. -/
def GeometricCosetsStatement : Prop :=
  ∀ (G H : GroupScheme (Spec (CommRingCat.of ℝ))) [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom] [IsAffineHom H.X.hom]
    (d : H ⟶ G), IsConnectedReductive G → IsDerivedSubgroup d →
    (∀ (τ : H ≅ H) (c : Polynomial ℝ), RealAdjointFiberStatement τ c) →
    ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      [ChartedSpace V (rationalPoints G)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)]
      (α : G ≅ G), GeometricallyInner α →
    let N := (rationalPoints.map d).range
    (∀ x, ∃ K : Set (rationalPoints G), K.Finite ∧
      closure (realOrbit α x) ⊆ ⋃ y ∈ K, realOrbit α y) ∧
    ∀ (h : Transfer.Archimedean.OrbitalStatement.{0}) (D : SourceData α),
      let A := realArchOrbital V D h
      ∀ δ ∈ realGeom V D h, ∃ (S : Set (rationalPoints G)) (s : Finset (rationalPoints G)),
        IsClosed S ∧ δ ∈ A.supported S ∧
        (∃ K : Set (rationalPoints G), K.Finite ∧ S ⊆ ⋃ y ∈ K, realOrbit α y) ∧
        S ⊆ (⋃ x ∈ s, leftFibre N x) ∧ (∀ x ∈ s, ∀ y ∈ s, y ∈ leftFibre N x → y = x)

end Langlands.Stabilization.Local.WeightedReal
