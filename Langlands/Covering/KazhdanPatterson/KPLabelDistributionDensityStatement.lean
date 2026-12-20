import Langlands.Representation.Archimedean.HarishChandraCharacterEigendistribution

/-! # Densities of summable families with a common infinitesimal character -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Langlands.KazhdanPatterson
open Langlands.Analysis Langlands.Archimedean Langlands.Geometry.Manifold MeasureTheory
open scoped Manifold ContDiff

/-- A sum at a fixed central label has a Haar density if the invariant
distributions are summable on every test and share central eigenvalues. -/
def KPLabelDistributionDensityStatement : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (G : Type) [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure], IsHarishChandraClass (G := G) 𝓘(ℝ, E) →
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  haveI : LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
  let U := UniversalEnvelopingAlgebra ℂ (ComplexGroupLieAlgebra 𝓘(ℝ, E) G)
  ∀ (ι : Type) (D : ι → ManifoldTestFunction 𝓘(ℝ, E) G →ₗ[ℂ] ℂ),
    (∀ i, IsConjugationInvariantDistribution 𝓘(ℝ, E) (D i)) →
    (∀ z : U, (∀ a, Commute z a) → ∃ c : ℂ, ∀ i f,
      D i (leftRegularTestEnvelopingAction 𝓘(ℝ, E) z f) = c * D i f) →
    (∀ f, Summable (fun i => D i f)) →
    ∃ Θ : G → ℂ, LocallyIntegrable Θ μ ∧
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ Θ {g | IsHarishChandraRegular 𝓘(ℝ, E) g} ∧
      ∀ f : ManifoldTestFunction 𝓘(ℝ, E) G,
        HasSum (fun i => D i f) (∫ x, f.val x * Θ x ∂μ)

end Langlands.KazhdanPatterson
