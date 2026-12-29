import Langlands.Stabilization.Local.WeightedReal.DerivedCharacters
import Langlands.Stabilization.Local.WeightedReal.RealMultiplier

/-! # Localization of regular sums on real derived cosets -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter
open Langlands.Analysis Langlands.GroupScheme Langlands.Endoscopy
open SimultaneousTransfer GeometricTransfer Transfer.Archimedean
open scoped CategoryTheory.MonObj Manifold ContDiff Topology
  SimultaneousTransfer.PointInstances Transfer.Archimedean

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- A smooth real cutoff constant on derived cosets. -/
def IsFibreCutoff (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type} [Group X] [TopologicalSpace X] [ChartedSpace V X]
    (N : Subgroup X) (x : X) (K : Set X) (b : X → ℝ) : Prop :=
  ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ b ∧
  (∀ y, b y ∈ Set.Icc 0 1) ∧
  (∀ y z, z ∈ leftFibre N y → b z = b y) ∧
  (∀ y ∈ leftFibre N x, ∀ᶠ z in 𝓝 y, b z = 1) ∧
  ∀ y ∈ K, ∀ᶠ z in 𝓝 y, b z = 0

set_option maxHeartbeats 1000000 in
/-- The fibre property of regular sums in MW II.1.10 (5), with smooth separation
of a derived coset from compact sets for the real chart. -/
def StableFibreCutoffStatement : Prop :=
  ∀ (G H : GroupScheme (Spec (CommRingCat.of ℝ))) [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    (d : H ⟶ G), IsConnectedReductive G → IsDerivedSubgroup d →
    ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      [ChartedSpace V (rationalPoints G)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)]
      (α : G ≅ G), GeometricallyInner α →
    let N := (rationalPoints.map d).range
    (∀ x y, geometricConjugate α x y → y ∈ leftFibre N x) ∧
    (∀ x K, IsCompact K → Disjoint (leftFibre N x) K → ∃ b, IsFibreCutoff V N x K b) ∧
    ∀ (h : Transfer.Archimedean.OrbitalStatement.{0}) (D : SourceData α)
      (m : rationalPoints G → ℂ) (hm : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℂ) ∞ m),
      (∀ y z, z ∈ leftFibre N y → m z = m y) →
      ∀ (p : Regular α) (T : StableRepresentatives α p) f,
        (∑ q ∈ T.reps, realSourceForm V D q h (smoothTestMul V hm f)) =
          m p.val * ∑ q ∈ T.reps, realSourceForm V D q h f

#check IsFibreCutoff
#check StableFibreCutoffStatement

end Langlands.Stabilization.Local.WeightedReal
