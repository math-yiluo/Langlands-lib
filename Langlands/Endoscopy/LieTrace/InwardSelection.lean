import Langlands.Endoscopy.LieTrace.CutoffSelection

/-! # The signed constant term for inward chamber displacements -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open MeasureTheory GMFamily Weighted ChamberCones
open scoped ENNReal
universe u v w z

/-- Interpolation for the displacements `H + r • K` at positive nodes,
with the sign of the relative dimension at the origin. -/
def InwardSelectionStatement : Prop :=
  ∀ (d : ℕ) {T : Type v} [AddCommGroup T] [MeasurableSpace T] [MeasurableAdd₂ T] [MeasurableNeg T]
    (μ : Measure T) [μ.IsAddLeftInvariant] [SFinite μ] (D : Set T),
    MeasurableSet D → μ D ≠ 0 → μ D ≠ ∞ →
    ∀ {W : Type w} [Fintype W] [Nonempty W] {I : Type z} [Fintype I]
      (κ : Fin (d + 1) → W → T → I), (∀ j w i, MeasurableSet {t | κ j w t = i}) →
    ∃ C : I → ℂ, (∑ i, ‖C i‖) ≤ (∑ j, ‖cutoffCoeff d j‖) ^ 2 ∧
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      {R : Finset E} {a : Submodule ℝ E}, IsRootSet R → IsLeviSpace R a →
    Module.finrank ℝ (relativeSpace R a) ≤ d →
    ∀ (H K : Finset E → a), IsPositiveOrthogonalSet R a (-H) →
    (∀ j : Fin (d + 1), IsPositiveOrthogonalSet R a (H + ((j.val : ℝ) + 1) • K)) →
    letI : MeasurableSpace E := borel E
    letI : BorelSpace E := ⟨rfl⟩
    let ν := (volume : Measure (relativeSpace R a))
    ∀ (Λ : AddSubgroup T) [Countable Λ] (Γ : AddSubgroup (relativeSpace R a)) [Countable Γ]
      (F : Set (relativeSpace R a)), IsAddFundamentalDomain Λ D μ →
    IsAddFundamentalDomain Γ F ν → ν F ≠ 0 → ν F ≠ ∞ →
    ∀ (p : W → T →+ relativeSpace R a),
    (∀ w, Measurable (p w)) → (∀ w, Function.Surjective (p w)) →
    (∀ w, ∀ t ∈ Λ, p w t ∈ Γ) →
    ∀ (σ : parabolics R a → Equiv.Perm W) (b : I → ℂ) (c : ℂ),
    (∀ (j : Fin (d + 1)) w, ∀ t ∈ D, ∃ (Z : Finset E → a) (A : Finset Γ),
      IsPositiveOrthogonalSet R a Z ∧
      (∀ P : parabolics R a, point Z P = point (H + ((j.val : ℝ) + 1) • K) P - p (σ P w) t) ∧
      (∀ y : Γ, y ∈ A ↔ y.val ∈ convexHull ℝ (Set.range (point (R := R) Z))) ∧
      b (κ j w t) = A.card * c) →
    ∑ i, C i * b i = (c / ν.real F) * (-1 : ℂ) ^ Module.finrank ℝ (relativeSpace R a) *
      twistedWeight R a H

end Langlands.Endoscopy.LieTrace
