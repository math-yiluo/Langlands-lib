import Langlands.Stabilization.Local.WeightedReal.RealOrbitalActions

/-! # Order zero and restriction of real orbital forms -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.Analysis Langlands.GroupScheme Langlands.Endoscopy
open SimultaneousTransfer GeometricTransfer Transfer.Archimedean
open scoped CategoryTheory.MonObj Manifold ContDiff Topology
  SimultaneousTransfer.PointInstances Transfer.Archimedean

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- Order zero on compact supports, in the test topology of the real chart. -/
def OrderZeroOnCompacts (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type} [TopologicalSpace X] [ChartedSpace V X]
    (F : ManifoldTestFunction 𝓘(ℝ, V) X →ₗ[ℂ] ℂ) : Prop :=
  ∀ K : Set X, IsCompact K → ∃ C : ℝ, 0 ≤ C ∧
    ∀ f : ManifoldTestFunction 𝓘(ℝ, V) X, tsupport f.val ⊆ K →
      ∀ B : ℝ, (∀ y ∈ K, ‖f.val y‖ ≤ B) → ‖F f‖ ≤ C * B

/-- Dependence only on the values of a raw test along a subset of the chart. -/
def DeterminedOn (A : ArchOrbital.{0,0,0}) (S : Set A.X) (δ : A.Q →L[ℂ] ℂ) : Prop :=
  ∀ f g : A.tests.Test, Set.EqOn (A.value f) (A.value g) S → δ (A.proj f) = δ (A.proj g)

set_option maxHeartbeats 1400000 in
/-- Analytic properties of the orbital span used for real central reduction. -/
def RealOrbitalOrderStatement : Prop :=
  ∀ (G : GroupScheme (Spec (CommRingCat.of ℝ))) [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [ChartedSpace V (rationalPoints G)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)]
    (α : G ≅ G) (D : SourceData α) (C : ∀ p, RealCentralizer α p)
    (hint : RealOrbitalIntegrable V D C),
    letI := Langlands.AlgebraicGeometry.PointTopology.rationalPoint_t2Space ℝ G
    let O := realOrbitForm V D C hint
    (∀ F ∈ orbitalSpan O, OrderZeroOnCompacts V F ∧
      Continuous[testTopology V (rationalPoints G), _] F) ∧
    ∀ h : Transfer.Archimedean.OrbitalStatement.{0},
    let A := realArchOrbital V D h
    let M := realOrbital V D C h hint
    (M.map (orbitalPull A) = orbitalSpan O ↔ ∀ t, A.tests.kernel ≤ LinearMap.ker (O t)) ∧
    ∀ (S : Set (rationalPoints G)), IsClosed S →
      ∀ δ ∈ M, δ ∈ A.supported S ↔ DeterminedOn A S δ

#check OrderZeroOnCompacts
#check DeterminedOn
#check RealOrbitalOrderStatement

end Langlands.Stabilization.Local.WeightedReal
