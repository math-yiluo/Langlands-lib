import Mathlib.Algebra.Algebra.Operations
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Abel

/-! # Commuting a sum of squares with a product of Lie directions -/

noncomputable section

open Function Set
open scoped Pointwise

set_option autoImplicit false

namespace Langlands.Analysis.SumOfSquares

variable {A : Type*} [Ring A] {ι : Type*} (X : ι → A)

/-- The product obtained by applying `X` to a list of directions, in list order. -/
def wordProduct (w : List ι) : A := (w.map X).prod

@[simp] theorem wordProduct_nil : wordProduct X [] = 1 :=
  rfl

@[simp] theorem wordProduct_cons (i : ι) (w : List ι) :
    wordProduct X (i :: w) = X i * wordProduct X w :=
  rfl

theorem wordProduct_append (w v : List ι) :
    wordProduct X (w ++ v) = wordProduct X w * wordProduct X v := by
  simp [wordProduct, List.prod_append]

private theorem commutator_mul_left (a b c : A) :
    (a * b) * c - c * (a * b) = a * (b * c - c * b) + (a * c - c * a) * b := by
  simp only [mul_sub, sub_mul, mul_assoc]
  abel

private theorem commutator_mul_right (a b c : A) :
    a * (b * c) - (b * c) * a = (a * b - b * a) * c + b * (a * c - c * a) := by
  simp only [mul_sub, sub_mul, mul_assoc]
  abel

variable [Algebra ℂ A]

/-- The span of the products of exactly `m` directions. -/
def wordProductSpan (m : ℕ) : Submodule ℂ A :=
  Submodule.span ℂ (range fun w : Fin m → ι => wordProduct X (List.ofFn w))

theorem wordProduct_mem_wordProductSpan (w : List ι) :
    wordProduct X w ∈ wordProductSpan X w.length := by
  apply Submodule.subset_span
  refine ⟨w.get, ?_⟩
  change wordProduct X (List.ofFn w.get) = wordProduct X w
  rw [List.ofFn_get]

theorem direction_mem_wordProductSpan (i : ι) : X i ∈ wordProductSpan X 1 := by
  simpa using wordProduct_mem_wordProductSpan X [i]

theorem wordProductSpan_mul_le (m n : ℕ) :
    wordProductSpan X m * wordProductSpan X n ≤ wordProductSpan X (m + n) := by
  rw [wordProductSpan, wordProductSpan, Submodule.span_mul_span, Submodule.span_le]
  rintro a ⟨b, ⟨w, rfl⟩, c, ⟨v, rfl⟩, rfl⟩
  change wordProduct X (List.ofFn w) * wordProduct X (List.ofFn v) ∈ wordProductSpan X (m + n)
  rw [← wordProduct_append]
  simpa only [List.length_append, List.length_ofFn] using
    wordProduct_mem_wordProductSpan X (List.ofFn w ++ List.ofFn v)

theorem mul_mem_wordProductSpan {m n : ℕ} {a b : A}
    (ha : a ∈ wordProductSpan X m) (hb : b ∈ wordProductSpan X n) :
    a * b ∈ wordProductSpan X (m + n) :=
  wordProductSpan_mul_le X m n (Submodule.mul_mem_mul ha hb)

variable [Fintype ι]

private theorem sumOfSquares_direction_commutator_mem
    (hX : ∀ i k, X i * X k - X k * X i ∈ wordProductSpan X 1) (k : ι) :
    (∑ i : ι, X i * X i) * X k - X k * (∑ i : ι, X i * X i) ∈ wordProductSpan X 2 := by
  have hi (i : ι) : (X i * X i) * X k - X k * (X i * X i) ∈ wordProductSpan X 2 := by
    rw [commutator_mul_left (X i) (X i) (X k)]
    have h₁ := mul_mem_wordProductSpan X (direction_mem_wordProductSpan X i) (hX i k)
    have h₂ := mul_mem_wordProductSpan X (hX i k) (direction_mem_wordProductSpan X i)
    exact Submodule.add_mem (wordProductSpan X 2) h₁ h₂
  have hm := Submodule.sum_mem (wordProductSpan X 2) (t := Finset.univ)
    (f := fun i : ι => (X i * X i) * X k - X k * (X i * X i)) fun i _ => hi i
  simpa only [Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum] using hm

private theorem sumOfSquares_word_commutator_mem
    (hX : ∀ i k, X i * X k - X k * X i ∈ wordProductSpan X 1) (w : List ι) :
    (∑ i, X i * X i) * wordProduct X w - wordProduct X w * (∑ i, X i * X i) ∈
      wordProductSpan X (w.length + 1) := by
  let Q : A := ∑ i, X i * X i
  change Q * wordProduct X w - wordProduct X w * Q ∈ _
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [wordProduct_cons, commutator_mul_right]
    have h₁ := mul_mem_wordProductSpan X (sumOfSquares_direction_commutator_mem X hX i)
      (wordProduct_mem_wordProductSpan X w)
    have h₂ := mul_mem_wordProductSpan X (direction_mem_wordProductSpan X i) ih
    exact Submodule.add_mem _ (by simpa [Nat.add_comm, Nat.add_left_comm] using h₁)
      (by simpa [Nat.add_comm, Nat.add_left_comm] using h₂)

/-- Commuting one minus a sum of squares with a word of length `m` gives a linear
combination of words of length `m+1`, when brackets of directions are in their span. -/
theorem one_sub_sumOfSquares_word_commutator_mem
    (hX : ∀ i k, X i * X k - X k * X i ∈ wordProductSpan X 1) (w : List ι) :
    (1 - ∑ i, X i * X i) * wordProduct X w - wordProduct X w * (1 - ∑ i, X i * X i) ∈
      wordProductSpan X (w.length + 1) := by
  have h := (wordProductSpan X (w.length + 1)).neg_mem (sumOfSquares_word_commutator_mem X hX w)
  convert h using 1
  simp only [sub_mul, mul_sub, one_mul, mul_one]
  abel

end Langlands.Analysis.SumOfSquares
