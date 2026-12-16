import Langlands.Covering.KazhdanPatterson.KPDiscreteWordComparisonStatement

noncomputable section
set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open MeasureTheory Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.Archimedean
open Langlands.Global Langlands.Automorphic Langlands.Unramified RankTwoMoments
open scoped _root_.InnerProductSpace ContDiff Manifold Classical
/-- A nonzero positive packet of square traces forces a nonzero aggregate
on the matching ordinary fibre, before identifying any of its local factors. -/
def KPDiscreteWordDetectionStatement : Prop :=
  ∀ (W I O A : Type) (_w₀ : W) (z : I → W → Pair) (x : O → W → Pair) (y : W → Pair),
    (∀ w, Hermitian (y w)) →
  let s := {j | ∀ w, RankTwoMoments.trace (x j w) = RankTwoMoments.trace (y w) ∧
    det (x j w) = det (y w)}
  ∀ (i : A → I) (c : A → ℝ), (∀ k, 0 ≤ c k) →
    (∃ k, 0 < c k) →
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (M : Type) [TopologicalSpace M] (J : ModelWithCorners ℝ E M)
    (G : Type) [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace M G] [LieGroup J ∞ G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure],
  let Test := ManifoldTestFunction J G
  ∀ (P : A → Test → ℂ) (b : Test → O → ℂ), (∀ k, KPManifoldTraceFactor J μ (P k)) →
    (∀ t : Test, ∃ (a : I → ℂ) (T U : List (W × ℕ × ℤ) → ℂ),
      KPDiscreteWordSum z a T ∧ KPDiscreteWordSum x (b t) U ∧ LineTrace (fun l => T l - U l) ∧
      KPDiscreteWordFibre z a y i ∧ ∀ k, a (i k) = c k * P k t) →
    (∀ t, HasSum (fun k => (c k : ℂ) * P k t) (∑' j : s, b t j.val)) ∧
    ∃ t, 0 < (∑' j : s, b t j.val).re

end Langlands.KazhdanPatterson
