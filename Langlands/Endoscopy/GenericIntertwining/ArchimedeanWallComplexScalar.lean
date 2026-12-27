import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallDensity

/-! # The complex rank-one scalar for polarized powers -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.ComplexKernel

open Langlands.LocalFactor.Archimedean.RealSwapGamma
open Finset
open scoped Real

private def fall (n : ℕ) (z : ℂ) : ℂ := ∏ i ∈ range n, (z - i)

private theorem fall_succ (n : ℕ) (z : ℂ) : fall (n + 1) z = fall n z * (z - n) :=
  prod_range_succ _ _

private theorem fall_shift (n : ℕ) (z : ℂ) : fall (n + 1) z = fall n (z - 1) * z := by
  unfold fall
  rw [prod_range_succ', Nat.cast_zero, sub_zero]
  congr 1
  apply prod_congr rfl
  intro i _
  push_cast
  ring

private theorem fall_ne (n : ℕ) {z : ℂ} (hz : z.im ≠ 0) : fall n z ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro i _ h
  apply hz
  rw [sub_eq_zero.mp h, Complex.natCast_im]

private theorem fall_reflect (n : ℕ) (z : ℂ) :
    fall n ((n : ℂ) - 1 - z) = (-1 : ℂ) ^ n * fall n z := by
  unfold fall
  rw [← prod_range_reflect (fun i : ℕ => z - i) n, show (-1 : ℂ) ^ n = ∏ _i ∈ range n, (-1 : ℂ) by simp, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  have h := mem_range.mp hi
  rw [Nat.cast_sub (by omega : i ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n)]
  push_cast
  ring

/-- Scalar of the complex chart with planar volume and shifted radial variable `t`. -/
def momentScalar (p q : ℕ) (t : ℂ) : ℂ :=
  π * fall p (t - q - 1) / fall (p + 1) t

theorem zero_left (q : ℕ) (t : ℂ) : momentScalar 0 q t = π / t := by
  simp [momentScalar, fall]

theorem zero_right (p : ℕ) {t : ℂ} (ht : t.im ≠ 0) : momentScalar p 0 t = π / t := by
  rw [momentScalar, Nat.cast_zero, sub_zero, fall_shift, mul_comm _ t,
    mul_div_mul_right _ _ (fall_ne p (by simpa using ht : (t - 1).im ≠ 0))]

set_option maxHeartbeats 500000 in
theorem recurrence (p q : ℕ) {t : ℂ} (ht : t.im ≠ 0) :
    momentScalar (p + 1) (q + 1) t = momentScalar p (q + 1) t -
      ((q : ℂ) + 1) / t * momentScalar p q (t - 1) := by
  have ht' : t ≠ 0 := by intro h; simp [h] at ht
  have h₁ : t - (↑p + 1 : ℂ) ≠ 0 := by
    intro h
    apply ht
    simp [sub_eq_zero.mp h]
  have h₂ := fall_ne (p + 1) ht
  have h₃ := fall_ne (p + 1) (by simpa using ht : (t - 1).im ≠ 0)
  have h₄ : fall (p + 1) (t - 1) * t = fall (p + 1) t * (t - (↑p + 1 : ℂ)) := by
    rw [← fall_shift, fall_succ (p + 1), Nat.cast_add, Nat.cast_one]
  unfold momentScalar
  rw [fall_succ (p + 1), fall_succ p, Nat.cast_add, Nat.cast_one, Nat.cast_add, Nat.cast_one,
    show t - 1 - q - 1 = t - (↑q + 1 : ℂ) - 1 by ring]
  rw [← mul_div_mul_comm, mul_comm t, h₄]
  field_simp
  ring

/-- Eigenvalue with the factor two of the self-dual complex measure. -/
def eigenvalue (p q : ℕ) (s : ℂ) : ℂ :=
  2 * momentScalar p q (s + ((p : ℂ) + q) / 2)

private theorem fall_pair (p q : ℕ) (t : ℂ) :
    fall p (t - q - 1) = (-1 : ℂ) ^ p * fall p ((p : ℂ) + q - t) := by
  rw [← fall_reflect]
  congr 1
  ring

private theorem pair (p q : ℕ) {t u : ℂ} (he : t + u = (p : ℂ) + q)
    (ht : t.im ≠ 0) (hu : u.im ≠ 0) :
    (2 * momentScalar p q t) * (2 * momentScalar p q u) =
      ((t - p) / (2 * π) * ((u - p) / (2 * π)))⁻¹ := by
  have ht' : t - p ≠ 0 := fun h => ht (by simp [sub_eq_zero.mp h])
  have hu' : u - p ≠ 0 := fun h => hu (by simp [sub_eq_zero.mp h])
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h₁ := fall_ne p ht
  have h₂ := fall_ne p hu
  have h₃ : (-1 : ℂ) ^ p * (-1 : ℂ) ^ p = 1 := by rw [← mul_pow]; simp
  unfold momentScalar
  rw [fall_pair p q t, fall_pair p q u, ← he, add_sub_cancel_left, add_sub_cancel_right,
    fall_succ, fall_succ]
  field_simp
  exact (sq _).trans h₃

set_option maxHeartbeats 600000 in
theorem opposite (p q : ℕ) {s : ℂ} (hs : s.im ≠ 0) :
    eigenvalue p q s * eigenvalue p q (-s) = (inducedPair ((p : ℤ) - q).natAbs s)⁻¹ := by
  unfold eigenvalue
  rw [pair p q (by ring) (by simpa using hs) (by simpa using hs), inducedPair]
  congr 1
  rcases le_total p q with h | h
  · rw [show ((p : ℤ) - q).natAbs = q - p by omega]
    rw [Nat.cast_sub h]
    ring
  · rw [show ((p : ℤ) - q).natAbs = p - q by omega, Nat.cast_sub h]
    ring

private theorem analytic_fall (n : ℕ) {s : ℂ} {g : ℂ → ℂ} (h : AnalyticAt ℂ g s) :
    AnalyticAt ℂ (fun z => fall n (g z)) s := by
  unfold fall
  exact Finset.analyticAt_fun_prod _ (fun i _ => h.sub analyticAt_const)

theorem meromorphic_eigenvalue (p q : ℕ) {s : ℂ} {g : ℂ → ℂ} (hg : AnalyticAt ℂ g s) :
    MeromorphicAt (fun z => eigenvalue p q (g z)) s := by
  unfold eigenvalue momentScalar
  refine (MeromorphicAt.const _ _).mul (MeromorphicAt.div
    ((MeromorphicAt.const _ _).mul ?_) ?_)
  · exact (analytic_fall p (((hg.add analyticAt_const).sub analyticAt_const).sub
      analyticAt_const)).meromorphicAt
  · exact (analytic_fall (p+1) (hg.add analyticAt_const)).meromorphicAt

theorem continuous_eigenvalue (p q : ℕ) {s : ℂ} (hs : s.im ≠ 0) :
    ContinuousAt (eigenvalue p q) s := by
  unfold eigenvalue momentScalar fall
  refine continuousAt_const.mul (ContinuousAt.div (continuousAt_const.mul ?_) ?_ ?_)
  · fun_prop
  · fun_prop
  · exact fall_ne (p+1) (by simpa using hs)

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.ComplexKernel
