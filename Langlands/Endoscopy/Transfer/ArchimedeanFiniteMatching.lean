import Langlands.Endoscopy.Transfer.ArchimedeanStableInterpolation
import Langlands.Endoscopy.Transfer.ArchimedeanMatching

/-! # Linear archimedean transfer on finitely many rows -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ContDiff Manifold
namespace Langlands.Endoscopy.Transfer.Archimedean
open Langlands.Analysis Langlands.GroupScheme SimultaneousTransfer
open scoped SimultaneousTransfer.PointInstances
universe u

/-- A single finite-rank map realizes matching on every row obtained from a
finite family by geometric conjugacy and rational central translation. -/
def FiniteMatchingStatement : Prop :=
  CentralAverageStatement.{u} → StableInterpolationStatement.{u} →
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
    ∀ (s : Finset (N.rows E)) (U : Set (rationalPoints H)),
      IsOpen U → (∀ i ∈ s, E.project i.val.val ∈ U) →
      ∃ (L : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G) →ₗ[ℂ] auxiliaryTests S W)
        (A : (↥s → ℂ) →ₗ[ℂ] auxiliaryTests S W) (K : Set (rationalPoints H)),
        IsCompact K ∧ K ⊆ U ∧
        (∀ f, Function.support (L f).val ⊆ E.project ⁻¹' K) ∧
        (∀ f (R : ∀ i : N.rows E, N.Representatives E i.val),
          L f = A (fun i => transferSum N D b i.val.val (R i.val) f)) ∧
        ∀ f, ∀ j : N.rows E, (∃ i ∈ s, ∃ c,
          geometricConjugate φ (E.includeCenter c * i.val.val) j.val.val) →
          ∀ (R : N.Representatives E j.val) (T : StableRepresentatives φ j.val),
            stableOrbitalIntegral S j.val T (L f) = transferSum N D b j.val R f

end Langlands.Endoscopy.Transfer.Archimedean
