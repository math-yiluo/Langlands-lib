import Langlands.Representation.Archimedean.HarishChandraCharacterEigendistribution

/-! # Density of summable weighted irreducible traces with a common central action -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Langlands.KazhdanPatterson
open Langlands.Analysis Langlands.Archimedean Langlands.Geometry.Manifold MeasureTheory
open Langlands.Analysis.OperatorIdeals
open scoped Manifold ContDiff _root_.InnerProductSpace

/-- Summable scalar multiples of trace-class irreducible unitary characters
on the same central eigensystem have a common sum density. -/
def KPArchTraceDensityStatement : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (G : Type) [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure], IsHarishChandraClass (G := G) 𝓘(ℝ, E) →
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  haveI : LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
  let U := UniversalEnvelopingAlgebra ℂ (ComplexGroupLieAlgebra 𝓘(ℝ, E) G)
  ∀ (ι : Type) (D : ι → ManifoldTestFunction 𝓘(ℝ, E) G →ₗ[ℂ] ℂ),
    (∀ i, ∃ (c : ℂ) (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V)
      (_ : CompleteSpace V) (σ : G →* (V →L[ℂ] V)) (hc : IsContinuousRepresentation σ),
      (∀ g x y, ⟪σ g x, σ g y⟫_ℂ = ⟪x,y⟫_ℂ) ∧ IsTopologicallyIrreducible σ ∧
      ∀ f, let L := integratedManifoldTestAction 𝓘(ℝ, E) σ hc μ f
           IsTraceClass L ∧ D i f = c * operatorTrace L) →
    (∀ z : U, (∀ a, Commute z a) → ∃ c : ℂ, ∀ i f,
      D i (leftRegularTestEnvelopingAction 𝓘(ℝ, E) z f) = c * D i f) →
    (∀ f, Summable (fun i => D i f)) →
    ∃ Θ : G → ℂ, LocallyIntegrable Θ μ ∧
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ Θ {g | IsHarishChandraRegular 𝓘(ℝ, E) g} ∧
      ∀ f : ManifoldTestFunction 𝓘(ℝ, E) G,
        HasSum (fun i => D i f) (∫ x, f.val x * Θ x ∂μ)

end Langlands.KazhdanPatterson
