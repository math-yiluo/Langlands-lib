import Langlands.Endoscopy.Weighted.TruncationAverage

/-! # Averaging lattice counts with different shifts in different chambers -/

namespace Langlands.Endoscopy.LieTrace
open MeasureTheory
open scoped ENNReal
universe u v w z

/-- A common average over all shifts gives the volume of the unshifted body.
Each chamber can permute the shifts separately. -/
def ChamberAverageStatement : Prop :=
  ∀ {T : Type u} [AddCommGroup T] [MeasurableSpace T] [MeasurableAdd₂ T] [MeasurableNeg T]
    {V : Type v} [AddCommGroup V] [MeasurableSpace V] [MeasurableAdd₂ V] [MeasurableNeg V]
    (μ : Measure T) [μ.IsAddLeftInvariant] [SFinite μ]
    (ν : Measure V) [ν.IsAddLeftInvariant] [SFinite ν]
    (Λ : AddSubgroup T) [Countable Λ] (Γ : AddSubgroup V) [Countable Γ]
    (D : Set T) (E : Set V), IsAddFundamentalDomain Λ D μ → MeasurableSet D → μ D ≠ ∞ →
    IsAddFundamentalDomain Γ E ν → ν E ≠ 0 → ν E ≠ ∞ →
    ∀ {W : Type w} [Fintype W] (p : W → T →+ V),
    (∀ w, Measurable (p w)) → (∀ w, Function.Surjective (p w)) →
    (∀ w, ∀ t ∈ Λ, p w t ∈ Γ) →
    ∀ (B : Set V), MeasurableSet B → ν B ≠ ∞ →
    ∀ {I : Type z} [Fintype I] (b : I → V → ℝ) (σ : I → Equiv.Perm W),
    (∀ v, B.indicator (1 : V → ℝ) v = ∑ i, b i v) →
    ∀ A : W → T → Finset Γ,
    (∀ t ∈ D, ∀ w, ∀ y : Γ, (A w t : Set Γ).indicator (1 : Γ → ℝ) y =
      ∑ i, b i (y.val + p (σ i w) t)) →
    Integrable (fun t => ∑ w, ((A w t).card : ℝ)) (μ.restrict D) ∧
      (∫ t in D, ∑ w, ((A w t).card : ℝ) ∂μ) =
        Fintype.card W * (μ.real D * ν.real B / ν.real E)

end Langlands.Endoscopy.LieTrace
