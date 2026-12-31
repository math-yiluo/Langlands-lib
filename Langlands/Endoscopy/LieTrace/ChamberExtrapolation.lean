import Langlands.Endoscopy.LieTrace.ChamberAverage
import Langlands.Endoscopy.LieTrace.ChamberCones
import Langlands.Endoscopy.Weighted.WeightHull
import Mathlib.LinearAlgebra.Lagrange

/-! # Extrapolation of lattice counts to the Arthur weight -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open MeasureTheory GMFamily Weighted ChamberCones
open scoped ENNReal
universe u v w

/-- Evaluation at zero from the nodes `1, ..., d + 1`. -/
def cutoffCoeff (d : ℕ) (j : Fin (d + 1)) : ℂ :=
  (Lagrange.basis Finset.univ (fun i : Fin (d + 1) => (i.val : ℂ) + 1) j).eval 0

/-- For a common upper bound on the relative ranks, the same linear
combination of averaged lattice counts extracts the weight in every Levi. -/
def ChamberExtrapolationStatement : Prop :=
  ∀ (d : ℕ) {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E}, IsRootSet R → IsLeviSpace R a →
    Module.finrank ℝ (relativeSpace R a) ≤ d →
    ∀ (H K : Finset E → a), IsPositiveOrthogonalSet R a (-H) → IsPositiveOrthogonalSet R a K →
    letI : MeasurableSpace E := borel E
    letI : BorelSpace E := ⟨rfl⟩
    let ν := (volume : Measure (relativeSpace R a))
    ∀ {T : Type v} [AddCommGroup T] [MeasurableSpace T] [MeasurableAdd₂ T] [MeasurableNeg T]
      (μ : Measure T) [μ.IsAddLeftInvariant] [SFinite μ]
      (Λ : AddSubgroup T) [Countable Λ] (Γ : AddSubgroup (relativeSpace R a)) [Countable Γ]
      (D : Set T) (F : Set (relativeSpace R a)), IsAddFundamentalDomain Λ D μ →
    MeasurableSet D → μ D ≠ ∞ → IsAddFundamentalDomain Γ F ν → ν F ≠ 0 → ν F ≠ ∞ →
    ∀ {W : Type w} [Fintype W] (p : W → T →+ relativeSpace R a),
    (∀ w, Measurable (p w)) → (∀ w, Function.Surjective (p w)) →
    (∀ w, ∀ t ∈ Λ, p w t ∈ Γ) →
    ∀ (σ : parabolics R a → Equiv.Perm W) (A : Fin (d + 1) → W → T → Finset Γ),
    (∀ j w, ∀ t ∈ D, ∃ Z : Finset E → a, IsPositiveOrthogonalSet R a Z ∧
      (∀ P : parabolics R a, point Z P = point (-H + ((j.val : ℝ) + 1) • K) P - p (σ P w) t) ∧
      ∀ y : Γ, y ∈ A j w t ↔ y.val ∈ convexHull ℝ (Set.range (point (R := R) Z))) →
    (∀ j, Integrable (fun t => ∑ w, ((A j w t).card : ℝ)) (μ.restrict D)) ∧
      ∑ j, cutoffCoeff d j * Complex.ofReal (∫ t in D, ∑ w, ((A j w t).card : ℝ) ∂μ) =
        ((Fintype.card W : ℂ) * μ.real D / ν.real F) * twistedWeight R a H

end Langlands.Endoscopy.LieTrace
