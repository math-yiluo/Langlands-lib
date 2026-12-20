import Langlands.Covering.KazhdanPatterson.KPArchTestSquareStatement

/-! # Spanning the tests on a finite Lie group cover by correlations -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Langlands.KazhdanPatterson
open Langlands.Analysis MeasureTheory
open scoped Manifold ContDiff

/-- On a finite cover of the units of a real algebra, arbitrary smooth compact
manifold tests belong to the complex span of the correlations used for squared
integrated actions. -/
def KPArchCorrelationSpanStatement : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] [MeasurableSpace G] [BorelSpace G]
    {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [CompleteSpace A]
    (q : G →* Aˣ), IsLocalHomeomorph q → Function.Surjective q → (q.ker : Set G).Finite →
    ∀ (μ : Measure G) [μ.IsHaarMeasure] [μ.IsInvInvariant],
    ∀ f : ManifoldTestFunction 𝓘(ℝ, E) G,
      f ∈ Submodule.span ℂ (Set.range (kpManifoldCorrelation (E := E) μ))

end Langlands.KazhdanPatterson
