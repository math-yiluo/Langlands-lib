import Langlands.Stabilization.Local.Archimedean.RationalPhi

/-! # Uniform compact types and gluing of real height cutoffs -/

noncomputable section
open Langlands.Analysis Langlands.Stabilization.Local.WeightedReal
open scoped Manifold ContDiff

namespace Langlands.Stabilization.Local.Archimedean

universe v w a k

/-- A common space of coefficient functions on the translating set. -/
def HasTranslateCoefficients {K : Type k} {X : Type w} (r : K → X → X)
    (W : Submodule ℂ (K → ℂ)) (f : X → ℂ) : Prop :=
  ∀ x, (fun k => f (r k x)) ∈ W

/-- The uniform finite type condition in the height presentation of the
almost compact quotient, for use in MW IX.6.6. -/
def FiniteCutoffsStatement : Prop :=
  ∀ (E : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type w} [TopologicalSpace X] [ChartedSpace E X]
    (A : Type a) [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (H : X → A) (hH : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, A) ∞ H)
    (N : Submodule ℂ (ManifoldTestFunction 𝓘(ℝ, E) X))
    (_hN : ∀ b, N ≤ N.comap (multiplyByCutoff E A hH b))
    {K : Type k} (r : K → X → X), (∀ k x, H (r k x) = H x) →
    ∀ q : heightQuotient E A H N,
      q ∈ finiteHeightQuotient E A H N r ↔
        ∃ W : Submodule ℂ (K → ℂ), W.FG ∧
          ∀ b, ∃ f : ManifoldTestFunction 𝓘(ℝ, E) X,
            N.mkQ f = quotientCutoffs E A H N q b ∧ HasTranslateCoefficients r W f.val

end Langlands.Stabilization.Local.Archimedean
