import Langlands.Global.WeightedIdealCount

/-! # Rational torus sums of ideal expansions -/

noncomputable section

open NumberField NumberField.mixedEmbedding Module Metric
open scoped nonZeroDivisors Pointwise Classical

namespace Langlands.Global.IdealCount

universe u v w

/-- A signed superposition of characteristic functions of products of fractional
ideals, restricted to points with nonzero coordinates. -/
def idealProfile {ι : Type v} {K : ι → Type u} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    {α : Type w} (I : α → ∀ i, (FractionalIdeal (𝓞 (K i))⁰ (K i))ˣ) (c : α → ℝ)
    (t : ∀ i, (K i)ˣ) : ℝ :=
  ∑' a, if ∀ i, (t i).val ∈ (I a i).val then c a else 0

/-- Summing the profile in dilated archimedean windows over the rational points
of a product of multiplicative groups gives the weighted normalized ideal counts. -/
def TorusIdealSumStatement : Prop :=
  ∀ {ι : Type v} [Fintype ι] (K : ι → Type u) [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    (r x : ι → ℝ), (∀ i, r i < 1) → (∀ i, 0 < x i) →
    ∀ {α : Type w} (I : α → ∀ i, (FractionalIdeal (𝓞 (K i))⁰ (K i))ˣ) (c : α → ℝ),
      Summable (fun a => c a * ∏ i, mass (I a i)) →
      HasSum (fun t : ∀ i, (K i)ˣ =>
        if ∀ i, mixedEmbedding (K i) (t i) ∈ x i • closedBall (1 : mixedSpace (K i)) (r i)
        then idealProfile I c t / ∏ i, x i ^ finrank ℚ (K i) else 0)
        (∑' a, c a * ∏ i, count (I a i) (r i) (x i))

end Langlands.Global.IdealCount
