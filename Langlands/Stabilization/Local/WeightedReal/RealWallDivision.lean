import Langlands.Stabilization.Local.WeightedReal.RootComparison
import Langlands.Stabilization.Local.WeightedReal.RealPolynomialSublevel

/-! # Removing root factors from varying real polynomial weights -/

noncomputable section

open Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- A product of linear root denominators, allowing multiplicities. -/
def wallProduct {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (l : List E) (H : E) : ℝ := (l.map fun α => ⟪α, H⟫).prod

/-- Two-sided control on a set of uniformly positive volume suffices for
smooth cancellation of root factors and nonvanishing of the polynomial family. -/
def RealWallDivisionStatement
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (T : Finset E) (l : List E) (μ : Measure V) [μ.IsAddHaarMeasure]
    (N : E × V → F) (d : ℕ) : Prop :=
  let p := fun H x => (wallProduct l H)⁻¹ • N (H, x)
  0 ∉ T → (∀ α ∈ l, α ∈ T) → ContDiff ℝ ∞ N →
  (∃ (K : Set V) (b B c : ℝ), IsCompact K ∧ 0 < b ∧ 0 < c ∧
    ∀ᶠ H in 𝓝[regularHeights T] (0 : E), PolynomialOnLines d (p H) ∧
      c ≤ μ.real {x ∈ K | b ≤ ‖p H x‖ ∧ ‖p H x‖ ≤ B}) →
  ∃ W : E × V → F, ContDiff ℝ ∞ W ∧
    ∀ᶠ H in 𝓝 (0 : E), (∀ x, N (H, x) = wallProduct l H • W (H, x)) ∧
      PolynomialOnLines d (fun x => W (H, x)) ∧ ∃ x, W (H, x) ≠ 0

#check RealWallDivisionStatement

end Langlands.Stabilization.Local.WeightedReal
