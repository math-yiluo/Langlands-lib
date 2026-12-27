import Langlands.Endoscopy.Transfer.ArchimedeanFiniteSums

/-! # Compact lifting and a dense family criterion for archimedean transfer -/

noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped CategoryTheory.MonObj ContDiff Manifold
namespace Langlands.Endoscopy.Transfer.Archimedean
open Langlands.Analysis Langlands.GroupScheme SimultaneousTransfer
open Langlands.Geometry.Manifold GeometricTransfer GeometricTransfer.ArchIntegrals
open scoped SimultaneousTransfer.PointInstances
universe u

section Stages

variable {V W : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {G : Type u} [Group G] [TopologicalSpace G] [ChartedSpace V G] [LieGroup 𝓘(ℝ, V) ∞ G]
  {J : Type u} [Group J] [TopologicalSpace J] [ChartedSpace W J] [LieGroup 𝓘(ℝ, W) ∞ J]
  {H : Type u} [TopologicalSpace H] {p : J → H}
  (A : ArchTest.Space 𝓘(ℝ, V) G (id : G → G)) (B : ArchTest.Space 𝓘(ℝ, W) J p)

/-- Approximation within some fixed support bound for each individual test. -/
def StageDense (P : Set A.tests) : Prop :=
  ∀ f : A.tests, ∃ (K : Compacts G) (x : A.stage K), x.val = f ∧
    x ∈ @closure _ (A.stageTopology K) {y : A.stage K | y.val ∈ P}

/-- The support bound for the lift depends only on the source support bound. -/
def CompactLifts (R : A.tests → B.tests → Prop) : Prop :=
  ∀ K, ∃ L, ∀ C : Set (A.stage K), @IsCompact _ (A.stageTopology K) C →
    ∃ Z : Set (B.stage L), @IsCompact _ (B.stageTopology L) Z ∧
      ∀ x ∈ C, ∃ y ∈ Z, R x.val y.val

/-- Scalar comparison on a family of source tests with common support and
word bounds for the auxiliary witnesses over each compact source family. -/
def CompactInequalities {Idx : Type u} (P : Set A.tests) (a : Idx → A.tests → ℂ)
    (d : Idx → B.tests → ℂ) : Prop :=
  ∀ K (C : Set (A.stage K)), @IsCompact _ (A.stageTopology K) C →
    ∃ L M, ∀ x ∈ C, x.val ∈ P → ∀ (s : Finset Idx) (c : Idx → ℂ) (r : ℝ),
      r < (∑ i ∈ s, c i * a i x.val).re →
      ∃ y : B.stage L, WordBounds B L M y ∧ r < (∑ i ∈ s, c i * d i y.val).re

end Stages

/-- Transfer for every test, compact lifting of matching tests, and uniform
finite inequalities on a dense family are equivalent. -/
def LimitsStatement : Prop :=
  OrbitalStatement.{u} → MatchingStatement.{u} → FiniteSumsStatement.{u} →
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
      (P : Set (ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G))),
    let A := ArchTest.source 𝓘(ℝ, V) (rationalPoints G)
    StageDense A P →
      let existsTransfer := ∀ f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G),
        ∃ g : auxiliaryTests S W, Matches N D S b f g
      (existsTransfer ↔ CompactLifts A (aux S W) (fun f g => Matches N D S b f (toAux S W g))) ∧
      (existsTransfer ↔ CompactInequalities A (aux S W) P
        (fun δ : N.rows E => transferSum N D b δ.val (R δ))
        (fun δ g => stableOrbitalIntegral S δ.val (T δ) (toAux S W g)))

end Langlands.Endoscopy.Transfer.Archimedean
