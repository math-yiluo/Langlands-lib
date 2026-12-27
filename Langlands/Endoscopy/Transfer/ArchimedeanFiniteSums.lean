import Langlands.Endoscopy.GeometricTransfer.ArchIntegrals
import Langlands.Endoscopy.GeometricTransfer.ArchStageTopology

/-! # A dual test for smooth archimedean transfer -/

noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped CategoryTheory.MonObj ContDiff Manifold
namespace Langlands.Endoscopy.Transfer.Archimedean
open Langlands.Analysis Langlands.GroupScheme SimultaneousTransfer
open Langlands.Geometry.Manifold GeometricTransfer GeometricTransfer.ArchIntegrals
open scoped SimultaneousTransfer.PointInstances
universe u

/-- On a fixed support stage, impose bounds for each word of Lie derivatives
on each compact subset of the group upstairs. -/
def WordBounds {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {J : Type u} [Group J] [TopologicalSpace J] [ChartedSpace W J] [LieGroup 𝓘(ℝ, W) ∞ J]
    {H : Type u} [TopologicalSpace H] {p : J → H} (A : ArchTest.Space 𝓘(ℝ, W) J p)
    (K : Compacts H) (M : List (GroupLieAlgebra 𝓘(ℝ, W) J) → Compacts J → ℝ)
    (g : A.stage K) : Prop :=
  ∀ w L, ∀ x ∈ L, ‖A.coordinates K g w x‖ ≤ M w L

/-- One smooth match is equivalent to scalar inequalities for finite sums
of orbital integrals with a common support bound and derivative bounds. -/
def FiniteSumsStatement : Prop :=
  OrbitalStatement.{u} → MatchingStatement.{u} →
  ∀ {F : Type u} [RCLike F] (G H J : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom J.X.hom]
    [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine J.X.left]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
    (V W : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [ChartedSpace V (rationalPoints G)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)]
    [ChartedSpace W (rationalPoints J)] [LieGroup 𝓘(ℝ, W) ∞ (rationalPoints J)]
    (α : G ≅ G) (θ : H ≅ H) (φ : J ≅ J) (N : NormData α θ) (D : SourceData α)
    (E : Auxiliary θ φ) (S : StableData E) (b : N.Pairs E → ℂˣ),
    FactorLaw N D S b → CompatibleMeasures N D S →
    ∀ (R : ∀ δ : N.rows E, N.Representatives E δ.val)
      (T : ∀ δ : N.rows E, StableRepresentatives φ δ.val)
      (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)),
      (∃ g : auxiliaryTests S W, Matches N D S b f g) ↔
        ∃ K M, ∀ (s : Finset (N.rows E)) (c : N.rows E → ℂ) (r : ℝ),
          r < (∑ δ ∈ s, c δ * transferSum N D b δ.val (R δ) f).re →
          ∃ g : (aux S W).stage K, WordBounds (aux S W) K M g ∧
            r < (∑ δ ∈ s, c δ * stableOrbitalIntegral S δ.val (T δ) (toAux S W g.val)).re

end Langlands.Endoscopy.Transfer.Archimedean
