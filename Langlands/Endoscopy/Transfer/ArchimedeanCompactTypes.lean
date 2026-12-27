import Langlands.Endoscopy.Transfer.ArchimedeanLimits

/-! # Compact types in archimedean source stages -/

noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Set
open scoped CategoryTheory.MonObj ContDiff Manifold
namespace Langlands.Endoscopy.Transfer.Archimedean
open Langlands.Analysis Langlands.GroupScheme SimultaneousTransfer GeometricTransfer
open scoped SimultaneousTransfer.PointInstances
universe u

/-- The span of all left and right translates by the two subgroups is
finite dimensional in the space of complex functions on the source group. -/
def BiFinite {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {G : Type u} [Group G] [TopologicalSpace G] [ChartedSpace V G]
    (L R : Subgroup G) (f : ManifoldTestFunction 𝓘(ℝ, V) G) : Prop :=
  FiniteDimensional ℂ (Submodule.span ℂ (range fun k : L × R =>
    fun x : G => f.val ((k.1.val)⁻¹ * x * k.2.val)))

/-- Density on every invariant support stage and approximation of arbitrary
smooth compactly supported tests on a fixed stage depending on the test. -/
def CompactTypesStatement : Prop :=
  ∀ {F : Type u} [RCLike F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [ChartedSpace V (rationalPoints G)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)]
    (L R : Subgroup (rationalPoints G)), IsCompact (L : Set (rationalPoints G)) →
    IsCompact (R : Set (rationalPoints G)) →
    let A := ArchTest.source 𝓘(ℝ, V) (rationalPoints G)
    (∀ K : Compacts (rationalPoints G),
      (∀ x ∈ K, ∀ l ∈ L, ∀ r ∈ R, l * x * r ∈ K) →
      @Dense _ (A.stageTopology K) {f : A.stage K | BiFinite L R f.val}) ∧
    StageDense A {f | BiFinite L R f}

end Langlands.Endoscopy.Transfer.Archimedean
