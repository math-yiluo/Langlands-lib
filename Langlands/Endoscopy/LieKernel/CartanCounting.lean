import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.GroupTheory.DoubleCoset

/-! # A counting criterion for Cartan truncation -/

open MeasureTheory
namespace Langlands.Endoscopy.LieKernel

universe u v w

/-- Count contributing double cosets in a truncation. A contributing
parameter can be replaced by any lattice element with nonpositive weights
where the original weights are small, at the cost of fixed compact factors
around the subgroup. -/
def CartanCountingStatement : Prop :=
  ∀ {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [T2Space Γ]
    (T : Subgroup Γ), IsClosed (T : Set Γ) →
    ∀ (dt : Measure T), dt.IsHaarMeasure →
    ∀ (h : Γ → ℝ), h 1 = 0 → (∀ g, h g⁻¹ = h g) →
      (∀ x y, h (x * y) ≤ h x + h y) → Continuous h →
      (∀ x, IsCompact {g | h g ≤ x}) → (∀ x, IsOpen {g | h g ≤ x}) →
      (∃ (A : ℝ) (d : ℕ), 0 < A ∧ ∀ x : ℝ, 0 ≤ x →
        dt.real {t : T | h t.val ≤ x} ≤ A * (x + 1) ^ d) →
    ∀ (K : Subgroup Γ), IsCompact (K : Set Γ) → IsOpen (K : Set Γ) →
    ∀ {L : Type v} [AddCommGroup L] (a : L → Γ),
      (∀ x y, a (x + y) = a x * a y) →
      (∀ x y, a x ∈ DoubleCoset.doubleCoset (a y) K K → x = y) →
    ∀ {ι : Type w} [Fintype ι] (w : ι → L →+ ℤ) (b : ℕ) (R W : Set Γ),
      IsCompact R → IsCompact W →
    ∀ (X : ℕ → Set Γ),
      (∀ n, ∀ g ∈ X n, ∃ u ∈ R, ∃ v ∈ R, ∃ y : L, g = u * a y * v ∧
        ∀ z : L, (∀ i, w i y ≤ ↑(b * (n + 1)) → w i z ≤ 0) →
          ∃ p ∈ W, ∃ q ∈ W, ∃ t : T, a z = p * t.val * q) →
    ∃ (A : ℝ) (d : ℕ), 0 < A ∧ ∀ (n : ℕ) (C : Set Γ), IsCompact C → ∀ ε : ℝ, 0 < ε →
      ∃ (D : Set Γ) (m : ℝ) (s : Finset Γ),
        IsCompact D ∧ IsOpen D ∧ 0 < m ∧
        (∀ b ∈ C, ∀ c ∈ C, |dt.real {t : T | b * t.val * c ∈ D} - m| ≤ ε * m) ∧
        (s.card : ℝ) ≤ A * ((n : ℝ) + 1) ^ d * m ∧
        ∀ g ∈ D, g ∈ X n → ∃ r ∈ s, g ∈ DoubleCoset.doubleCoset r K K

end Langlands.Endoscopy.LieKernel
