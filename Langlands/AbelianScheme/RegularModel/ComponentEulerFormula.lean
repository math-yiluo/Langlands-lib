import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The Euler characteristic of a sum of curve components -/

open scoped BigOperators

namespace Langlands.AbelianScheme

section Intersection

variable {V : Type*} [Fintype V] (A : Matrix V V ℤ)

private def intersectionPairing (a b : V → ℤ) : ℤ :=
  ∑ i, ∑ j, a i * b j * A i j

private theorem intersectionPairing_add_left (a a' b : V → ℤ) :
    intersectionPairing A (a + a') b = intersectionPairing A a b + intersectionPairing A a' b := by
  simp only [intersectionPairing, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private theorem intersectionPairing_add_right (a b b' : V → ℤ) :
    intersectionPairing A a (b + b') = intersectionPairing A a b + intersectionPairing A a b' := by
  simp only [intersectionPairing, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

private theorem intersectionPairing_symm (hS : A.IsSymm) (a b : V → ℤ) :
    intersectionPairing A a b = intersectionPairing A b a := by
  unfold intersectionPairing
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hS.apply i j, mul_comm (b j) (a i)]

private theorem intersectionPairing_single_right [DecidableEq V] (a : V → ℤ) (i : V) :
    intersectionPairing A a (Pi.single i (1 : ℤ)) = ∑ j, a j * A j i := by
  unfold intersectionPairing
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single i]
  · simp
  · intro l _ hl
    rw [Pi.single_eq_of_ne hl, mul_zero, zero_mul]
  · simp

private theorem intersectionPairing_single_single [DecidableEq V] (i : V) :
    intersectionPairing A (Pi.single i (1 : ℤ)) (Pi.single i (1 : ℤ)) = A i i := by
  rw [intersectionPairing_single_right, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, zero_mul]
  · simp

private theorem sum_weighted_add_single [DecidableEq V] (a v : V → ℤ) (i : V) :
    (∑ j, (a + Pi.single i (1 : ℤ) : V → ℤ) j * v j) = (∑ j, a j * v j) + v i := by
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, zero_mul]
  · simp

/-- Iterating the Euler-characteristic change for adjoining one component
gives the quadratic component formula. The identity is written with both
sides multiplied by two. -/
theorem componentEulerFormula [DecidableEq V] (hA : A.IsSymm) (b : V → ℤ)
    (χ : (V → ℕ) → ℤ) (m : V → ℕ) (h0 : χ 0 = 0)
    (hstep : ∀ (n : V → ℕ) (i : V), n + Pi.single i 1 ≤ m →
      χ (n + Pi.single i 1) = χ n + b i - ∑ j, (n j : ℤ) * A j i)
    (n : V → ℕ) (hn : n ≤ m) :
    2 * χ n = (∑ i, (n i : ℤ) * (2 * b i + A i i)) -
      ∑ i, ∑ j, (n i : ℤ) * (n j : ℤ) * A i j := by
  let c (a : V → ℕ) : V → ℤ := fun i ↦ (a i : ℤ)
  let d (i : V) := 2 * b i + A i i
  change 2 * χ n = (∑ i, c n i * d i) - intersectionPairing A (c n) (c n)
  let size (a : V → ℕ) := ∑ i, a i
  have hresult (s : ℕ) (a : V → ℕ) (ha : a ≤ m) (hs : size a = s) :
      2 * χ a = (∑ j, c a j * d j) - intersectionPairing A (c a) (c a) := by
    induction s using Nat.strong_induction_on generalizing a with
    | h s ih =>
      by_cases h : a = 0
      · subst a
        simp [h0, c, intersectionPairing]
      have hsome : ∃ i, a i ≠ 0 := by
        by_contra! hsome
        exact h (funext hsome)
      obtain ⟨i, hi⟩ := hsome
      let a' : V → ℕ := Function.update a i (a i - 1)
      have hsplit : a' + Pi.single i 1 = a := by
        funext j
        by_cases hj : j = i
        · subst j
          simpa [a'] using Nat.sub_add_cancel (Nat.pos_of_ne_zero hi)
        · simp [a', hj, Pi.single_eq_of_ne]
      have hle : a' ≤ a := by
        intro j
        simp [← hsplit]
      have hsize : size a' < s := by
        rw [← hs]
        apply Finset.sum_lt_sum (fun j _ ↦ hle j)
        exact ⟨i, Finset.mem_univ _, by simpa [a'] using Nat.sub_lt (Nat.pos_of_ne_zero hi) Nat.one_pos⟩
      have hi' := ih (size a') hsize a' (hle.trans ha) rfl
      have hχ := hstep a' i (hsplit.symm ▸ ha)
      rw [hsplit] at hχ
      have hc : c a = c a' + Pi.single i 1 := by
        rw [← hsplit]
        funext j
        by_cases hj : j = i <;> simp [c, hj, Pi.single_eq_of_ne]
      have hq : intersectionPairing A (c a) (c a) =
          intersectionPairing A (c a') (c a') +
            2 * (∑ j, c a' j * A j i) + A i i := by
        rw [hc, intersectionPairing_add_left, intersectionPairing_add_right, intersectionPairing_add_right,
          intersectionPairing_symm A hA (Pi.single i 1) (c a'),
          intersectionPairing_single_single, intersectionPairing_single_right]
        ring
      change χ a = χ a' + b i - (∑ j, c a' j * A j i) at hχ
      rw [show (∑ j, c a j * d j) = (∑ j, c a' j * d j) + d i by
        rw [hc]; exact sum_weighted_add_single (c a') d i, hq]
      dsimp only [d]
      linarith only [hi', hχ]
  exact hresult (size n) n hn rfl

end Intersection

end Langlands.AbelianScheme
