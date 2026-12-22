import Mathlib.GroupTheory.Index
import Mathlib.MeasureTheory.Group.FundamentalDomain

/-! # Comparison of Tamagawa volumes for the neutral component and the full group -/

namespace Langlands.Stabilization.Descent

open MeasureTheory Set

universe u v

/-- The reduced volume identity and Tamagawa comparison of VII.7.13.
The local component homomorphism need not be onto at the distinguished places. -/
def TamagawaComparisonStatement : Prop :=
  ∀ (G : Type u) [Group G] (H L : Subgroup G) [H.Normal] [H.FiniteIndex]
    (J C Z : Type u) [Group J] [Group C] [Group Z] [Finite C] [Finite Z]
    (c : J →* C) (M N : Type u) [AddCommGroup M] [AddCommGroup N]
    (r : M →+ N) [Finite r.ker] [r.range.FiniteIndex]
    (X : Type v) [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    [MulAction (L ⧸ H.subgroupOf L) X] [MeasurableConstSMul (L ⧸ H.subgroupOf L) X]
    [SMulInvariantMeasure (L ⧸ H.subgroupOf L) X μ]
    (t : Set X) (p : X → c.range × Z) (κ vH τH τI : ℝ),
    H ⊔ L = ⊤ →
    IsFundamentalDomain (L ⧸ H.subgroupOf L) t μ →
    (∀ q, MeasurableSet (p ⁻¹' {q})) →
    (∀ q : c.range × Z, ∃ e : X → X, MeasurePreserving e μ μ ∧ ∀ y, p (e y) = p y * q) →
    vH = μ.real (p ⁻¹' {1}) * Nat.card C * Nat.card Z →
    let x : ℝ := Nat.card r.ker / (r.range.index : ℝ)
    τH = κ * vH →
    τI = x * κ * μ.real t →
    μ.real t = (H.index : ℝ)⁻¹ * (Nat.card C : ℝ)⁻¹ * c.ker.index * vH ∧
    τI = τH * x * (H.index : ℝ)⁻¹ * c.ker.index * (Nat.card C : ℝ)⁻¹

end Langlands.Stabilization.Descent
