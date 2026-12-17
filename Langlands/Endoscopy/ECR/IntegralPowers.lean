import Langlands.Endoscopy.ECR.GradedDerivative

/-! # Integral powers alongside divided derivatives -/

noncomputable section
namespace Langlands.Endoscopy.ECR.GradedDerivative
open Packet
universe u v
variable {V : ℕ → Type u} [∀ n, AddCommGroup (V n)]
    {W : ℕ → Type v} [∀ n, AddCommGroup (W n)] [∀ n, Module ℂ (W n)]
    {d : ℕ} (D : ∀ m : ℕ, V (d+m+d) →ₗ[ℤ] V m) (T : ∀ m : ℕ, W (d+m+d) →ₗ[ℂ] W m)

private def fromRank {j m : ℕ} (f : V j →ₗ[ℤ] V m) (n : ℕ) : V n →ₗ[ℤ] V m :=
  if h : n = j then h.symm ▸ f else 0

/-- The integral power between two prescribed ranks, with no factorial denominator. -/
def power : (k m n : ℕ) → V n →ₗ[ℤ] V m
  | 0, m, n => fromRank (LinearMap.id (M := V m)) n
  | k+1, m, n => fromRank ((power k m (m+2*d*k)).comp (D (m+2*d*k))) n

@[simp] theorem power_self (m : ℕ) : power D 0 m m = LinearMap.id := by
  simp [power,fromRank]

theorem power_zero (k m n : ℕ) (h : n ≠ m + 2*d*k) : power D k m n = 0 := by
  cases k with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero] at h
    rw [power,fromRank,dite_eq_right h]
  | succ k =>
    rw [Nat.mul_succ] at h
    rw [power,fromRank,dite_eq_right (by omega)]

theorem power_succ (k m j : ℕ) :
    power D (k+1) m (d+j+d) = (power D k m j).comp (D j) := by
  by_cases h : j = m + 2*d*k
  · subst j
    rw [power,fromRank,dite_eq_left rfl]
  · rw [power_zero D k m j h,power_zero D (k+1) m _ (by rw [Nat.mul_succ]; omega),
      LinearMap.zero_comp]

theorem factorial_toRank_succ (k m j : ℕ) (x : W (d+j+d)) :
    ((k+1).factorial : ℂ) • toRank T (k+1) m (d+j+d) x =
      (k.factorial : ℂ) • toRank T k m j (T j x) := by
  rw [toRank_succ,smul_smul,Nat.factorial_succ,Nat.cast_mul,mul_comm,
    ← mul_assoc,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)),one_mul]

/-- A relation preserved by one step compares ordinary powers with factorial multiples
of the divided powers. No closure of the relation under division is needed. -/
theorem power_relation (R : ∀ i, V i → W i → Prop)
    (hzero : ∀ i, R i 0 0)
    (hstep : ∀ j x y, R (d+j+d) x y → R j (D j x) (T j y))
    (k m n : ℕ) {x : V n} {y : W n} (h : R n x y) :
    R m (power D k m n x) ((k.factorial : ℂ) • toRank T k m n y) := by
  by_cases hn : n = m + 2*d*k
  · induction k generalizing n with
    | zero =>
      simp only [Nat.mul_zero,Nat.add_zero] at hn
      subst n
      simpa only [power_self,LinearMap.id_apply,Nat.factorial_zero,Nat.cast_one,one_smul,
        toRank,LinearMap.comp_apply,divided_zero,Module.End.one_apply,
        DirectSum.component.lof_self] using h
    | succ k ih =>
      rw [Nat.mul_succ] at hn
      have he : n = d+(m+2*d*k)+d := by omega
      subst he
      rw [power_succ,LinearMap.comp_apply,factorial_toRank_succ]
      exact ih _ (hstep _ _ _ h) rfl
  · rw [power_zero D k m n hn,toRank_zero T k m n hn,LinearMap.zero_apply,
      LinearMap.zero_apply,smul_zero]
    exact hzero m

end Langlands.Endoscopy.ECR.GradedDerivative
