import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Order.Filter.Prod
import Mathlib.Topology.Order.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Uniform samples from several changes of variables -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- A finite number of functions, each controlled almost everywhere in its own
coordinates, are simultaneously bounded on uniformly large sets. This supplies
spatial samples whenever the norm on a chart is the exponential of their sum. -/
def RealSampleTransferStatement
    {E Q Z : Type*} [MeasurableSpace Q] [MeasurableSpace Z]
    {I : Type*} [Fintype I] {A : I → Type*} [∀ i, MeasurableSpace (A i)]
    (L : Filter E) [L.IsCountablyGenerated]
    (σ : Measure Z) [IsFiniteMeasure σ] [NeZero σ]
    (ν : ∀ i, Measure (A i)) [∀ i, IsFiniteMeasure (ν i)]
    (ψ : E → Z → Q) (φ : ∀ i, E → A i → Q) (f : I → E → Q → ℝ) : Prop :=
  (∀ᶠ H in L, Measurable (ψ H) ∧ ∀ i, Measurable (φ i H) ∧ Measurable (f i H) ∧
    σ.map (ψ H) ≤ (ν i).map (φ i H)) →
  (∀ i, ∀ᵐ a ∂ν i, ∃ B : ℝ, ∀ᶠ H in L, |f i H (φ i H a)| ≤ B) →
  Tendsto (fun t : E × ℝ => σ.real {z | ∃ i, t.2 < |f i t.1 (ψ t.1 z)|})
    (L ×ˢ atTop) (𝓝 0) ∧
  ∀ {V F Y : Type} [MeasurableSpace V] [Norm F] (μ : Measure V) (K : Set V)
    (π : Z → V) (h : Y → E) (x : Y → V) (p : Y → F) (r : ℝ),
    μ K ≠ ⊤ → Measurable π → σ.map π ≤ μ →
    (∀ᶠ H in L, ∀ᵐ z ∂σ, π z ∈ K ∧ ∃ y, h y = H ∧ x y = π z ∧
      ‖p y‖ = Real.exp (r + ∑ i, f i H (ψ H z))) →
    ∃ b B : ℝ, 0 < b ∧ ∀ᶠ H in L, σ.real Set.univ / 2 ≤
      μ.real {v ∈ K | ∃ y, h y = H ∧ x y = v ∧ b ≤ ‖p y‖ ∧ ‖p y‖ ≤ B}

#check RealSampleTransferStatement

end Langlands.Stabilization.Local.WeightedReal
