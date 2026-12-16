import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Int.ConditionallyCompleteOrder

/-! # Occurrence degrees in the support inequality -/

namespace Langlands.Ngo.Support

/-- The width of a finite nonempty set of perverse degrees, in unshifted indexing. -/
noncomputable def amplitude (occ : Set ℤ) : ℤ := sSup occ - sInf occ

/-- Numerical part of the passage from Ngô 7.3.2 to 7.2.2. Here `s` and `z` are the
base and support dimensions, `d` the relative dimension and `δ` the minimum affine
part dimension on the support. The last occurrence gives ordinary degree `max - z`. -/
def OccurrenceRangeStatement : Prop :=
  ∀ (occ : Set ℤ) (s z d δ : ℤ), occ.Finite → occ.Nonempty →
    (∀ n ∈ occ, 2 * (s + d) - n ∈ occ) →
    (∀ n ∈ occ, n - z ≤ 2 * d) →
    2 * (d - δ) ≤ amplitude occ →
      sSup occ ∈ occ ∧ sInf occ + sSup occ = 2 * (s + d) ∧
      s + d + (d - δ) ≤ sSup occ ∧ sSup occ - z ≤ 2 * d ∧
      s - z ≤ δ ∧ (s - z = δ → z + 2 * d ∈ occ)

end Langlands.Ngo.Support
