import Mathlib.Algebra.Module.End
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.Abel

/-! # A nilpotent product from a double commutator -/

open Module

set_option autoImplicit false

namespace Langlands.LinearAlgebra

private theorem pow_succ_mul_eq_of_commutator {R : Type*} [Ring R]
    {A B C : R} (hAB : A * B = B * A + C) (hAC : Commute A C) (n : ℕ) :
    A ^ (n + 1) * B = B * A ^ (n + 1) + (n + 1) • (C * A ^ n) := by
  induction n with
  | zero => simpa only [zero_add, pow_one, pow_zero, mul_one, one_nsmul] using hAB
  | succ n ih =>
    calc
      A ^ (n + 1 + 1) * B = A * (A ^ (n + 1) * B) := by rw [pow_succ', mul_assoc]
      _ = A * (B * A ^ (n + 1) + (n + 1) • (C * A ^ n)) := by rw [ih]
      _ = (B * A + C) * A ^ (n + 1) + (n + 1) • (C * A ^ (n + 1)) := by
        rw [mul_add, ← mul_assoc A B, hAB, mul_smul_comm, ← mul_assoc A C, hAC.eq, mul_assoc C A,
          ← pow_succ']
      _ = B * A ^ (n + 1 + 1) + (n + 1 + 1) • (C * A ^ (n + 1)) := by
        simp only [add_mul, mul_assoc B A, ← pow_succ', add_nsmul, one_nsmul]
        abel

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- In characteristic zero, if a nilpotent operator commutes with its
commutator with another operator, their product in that order is nilpotent. -/
def NilpotentCommutatorProductStatement [CharZero k] (A B : End k V) : Prop :=
  IsNilpotent A → Commute A (A * B - B * A) → IsNilpotent (A * B)

variable [CharZero k]

theorem nilpotentCommutatorProduct (A B : End k V) :
    NilpotentCommutatorProductStatement A B := by
  intro hA hAC
  let C := A * B - B * A
  let T := A * B
  obtain ⟨N, hN⟩ := hA
  have hAB : A * B = B * A + C := by dsimp [C]; abel
  have hpow (m : ℕ) (u : V) :
      (A ^ (m + 1)) (B u) =
        B ((A ^ (m + 1)) u) + (m + 1) • C ((A ^ m) u) :=
    LinearMap.congr_fun (pow_succ_mul_eq_of_commutator hAB hAC m) u
  have hCshift (m : ℕ) {x : V} (hx : A x = 0) (hm : x ∈ (A ^ m).range) :
      C x ∈ (A ^ (m + 1)).range := by
    obtain ⟨u, hu⟩ := hm
    have hAu : (A ^ (m + 1)) u = 0 := by
      rw [pow_succ', Module.End.mul_apply, hu, hx]
    have h := hpow m u
    rw [hAu, map_zero, zero_add, hu] at h
    have hn : ((m + 1 : ℕ) : k) ≠ 0 := by
      simpa only [Nat.cast_add, Nat.cast_one] using (Nat.cast_add_one_ne_zero (R := k) m)
    refine ⟨((m + 1 : ℕ) : k)⁻¹ • B u, ?_⟩
    rw [map_smul, h, ← Nat.cast_smul_eq_nsmul k, smul_smul,
      inv_mul_cancel₀ hn, one_smul]
  have hCzero (x : V) (hx : A x = 0) : (C ^ N) x = 0 := by
    have hr (m : ℕ) : (C ^ m) x ∈ (A ^ m).range := by
      induction m with
      | zero => rw [pow_zero, pow_zero]; exact ⟨x, rfl⟩
      | succ m ih =>
        rw [pow_succ' C, Module.End.mul_apply]
        apply hCshift m ?_ ih
        have h := LinearMap.congr_fun (hAC.pow_right m).eq x
        change A ((C ^ m) x) = (C ^ m) (A x) at h
        rw [h, hx, map_zero]
    have h := hr N
    rw [hN] at h
    obtain ⟨u, hu⟩ := h
    exact hu.symm
  have hT (m : ℕ) {x : V} (hx : (A ^ (m + 1)) x = 0) :
      (A ^ m) (T x) = (m + 1) • C ((A ^ m) x) := by
    have hh := hpow m x
    rw [hx, map_zero, zero_add] at hh
    change (A ^ m) (A (B x)) = _
    rwa [pow_succ, Module.End.mul_apply] at hh
  have hTstable (m : ℕ) {x : V} (hx : (A ^ (m + 1)) x = 0) :
      (A ^ (m + 1)) (T x) = 0 := by
    have h := LinearMap.congr_fun hAC.eq ((A ^ m) x)
    change A (C ((A ^ m) x)) = C (A ((A ^ m) x)) at h
    rw [pow_succ', Module.End.mul_apply] at hx ⊢
    rw [hT m (by rwa [pow_succ', Module.End.mul_apply]), map_nsmul, h, hx, map_zero, nsmul_zero]
  have hDrop (m : ℕ) {x : V} (hx : (A ^ (m + 1)) x = 0) :
      (A ^ m) ((T ^ N) x) = 0 := by
    have hh (i : ℕ) :
        (A ^ (m + 1)) ((T ^ i) x) = 0 ∧
          (A ^ m) ((T ^ i) x) = (((m + 1 : ℕ) : k) ^ i) • (C ^ i) ((A ^ m) x) := by
      induction i with
      | zero => simpa only [pow_zero, Module.End.one_apply, one_smul, and_true] using hx
      | succ i ih =>
        rw [pow_succ' T, Module.End.mul_apply]
        refine ⟨hTstable m ih.1, ?_⟩
        rw [hT m ih.1, ← Nat.cast_smul_eq_nsmul k, ih.2, map_smul, smul_smul,
          pow_succ' (C : End k V) i, Module.End.mul_apply, ← pow_succ']
    have hker : A ((A ^ m) x) = 0 := by simpa only [pow_succ', Module.End.mul_apply] using hx
    rw [(hh N).2, hCzero _ hker, smul_zero]
  have hTpow (m : ℕ) (x : V) (hx : (A ^ m) x = 0) : (T ^ (N * m)) x = 0 := by
    induction m generalizing x with
    | zero =>
      have h : x = 0 := by simpa using hx
      rw [h, map_zero]
    | succ m ih =>
      rw [Nat.mul_succ, pow_add, Module.End.mul_apply]
      exact ih _ (hDrop m hx)
  exact ⟨N * N, LinearMap.ext fun x ↦ hTpow N x (by rw [hN]; rfl)⟩

end Langlands.LinearAlgebra
