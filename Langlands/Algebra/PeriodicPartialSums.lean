import Langlands.MathlibBase
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Periodic
import Mathlib.Data.ZMod.Basic

/-! # Partial sums of a periodic sequence of torsion elements -/

namespace Langlands

open scoped BigOperators

variable {A : Type*} [AddCommGroup A]

/-- The sum of the terms with indices strictly smaller than `n`. -/
def partialSums (f : ℕ → A) (n : ℕ) : A := ∑ i ∈ Finset.range n, f i

@[simp]
theorem partialSums_zero (f : ℕ → A) : partialSums f 0 = 0 := by
  simp [partialSums]

theorem partialSums_succ (f : ℕ → A) (n : ℕ) :
    partialSums f (n + 1) = partialSums f n + f n :=
  Finset.sum_range_succ f n

theorem partialSums_add_period {f : ℕ → A} {P : ℕ} (hf : Function.Periodic f P) (n : ℕ) :
    partialSums f (n + P) = partialSums f n + partialSums f P := by
  have h (i : ℕ) : f (P + i) = f i := by
    rw [Nat.add_comm]
    exact hf i
  rw [Nat.add_comm n P, partialSums, Finset.sum_range_add]
  simp only [h, partialSums]
  exact add_comm _ _

theorem partialSums_mul_period {f : ℕ → A} {P : ℕ} (hf : Function.Periodic f P) (m : ℕ) :
    partialSums f (m * P) = m • partialSums f P := by
  induction m with
  | zero => simp
  | succ m hm => rw [Nat.succ_mul, partialSums_add_period hf, hm, succ_nsmul]

/-- A periodic sequence killed termwise by `E` has an additive primitive of period `E * P`. -/
theorem periodic_partialSums {f : ℕ → A} {P E : ℕ} (hf : Function.Periodic f P)
    (hE : ∀ i, E • f i = 0) : Function.Periodic (partialSums f) (E * P) := by
  have hEP : Function.Periodic f (E * P) := by
    clear hE
    induction E with
    | zero => simpa only [zero_mul] using Function.periodic_with_period_zero f
    | succ E h => rw [Nat.succ_mul]; exact h.add_period hf
  intro n
  rw [partialSums_add_period hEP, partialSums_mul_period hf]
  simp [partialSums, Finset.smul_sum, hE]

/-- The difference of the partial sums on the cyclic refinement is the pullback of `f`. -/
theorem exists_cyclicPrimitive {P E : ℕ} [NeZero (E * P)] (f : ZMod P → A)
    (hE : ∀ i, E • f i = 0) :
    ∃ g : ZMod (E * P) → A, g 0 = 0 ∧
      ∀ i, g (i + 1) - g i = f (ZMod.castHom (dvd_mul_left P E) (ZMod P) i) := by
  have hf : Function.Periodic (fun n : ℕ ↦ f (n : ZMod P)) P := by
    intro n
    simp
  let sums := partialSums (fun n : ℕ ↦ f (n : ZMod P))
  have hs : Function.Periodic sums (E * P) := periodic_partialSums hf (fun n ↦ hE n)
  refine ⟨fun i ↦ sums i.val, by simp [sums], ?_⟩
  intro i
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective i
  dsimp only
  rw [← Nat.cast_one, ← Nat.cast_add, ZMod.val_natCast, ZMod.val_natCast,
    hs.map_mod_nat, hs.map_mod_nat, map_natCast]
  dsimp only [sums]
  rw [partialSums_succ]
  exact add_sub_cancel_left _ _

end Langlands
