import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallHeisenberg
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallComplexScalar

/-! # Polarized scalar identities for a multipliable root -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Heisenberg

open Langlands.LocalFactor.Archimedean.RealSwapGamma Finset
open ComplexKernel (momentScalar zero_left)
open private fall fall_shift from
  Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallComplexScalar
open scoped Real

/-- Common denominator for a row of degree `n`. -/
def denom (m : ℤ) (n : ℕ) (s : ℂ) : ℂ := ∏ i ∈ range n, (s + 2 + m + 2 * i)

/-- Multiplier for `k` factors of the translated row and `p` of the original row. -/
def blend (m : ℤ) (k p : ℕ) (s : ℂ) : ℂ :=
  (∏ i ∈ range k, (2 * (s + i))) *
    (∏ i ∈ range p, (s - 2 - m - 2 * i)) / denom m (k+p) s

private theorem denom_succ (m : ℤ) (n : ℕ) (s : ℂ) :
    denom m (n+1) s = denom m n s * (s + 2 + m + 2 * n) := prod_range_succ _ _

private theorem denom_ne (m : ℤ) (n : ℕ) {s : ℂ} (hs : s.im ≠ 0) : denom m n s ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun i _ h => hs ?_
  simpa using congrArg Complex.im h

private theorem blend_zero (m : ℤ) (s : ℂ) : blend m 0 0 s = 1 := by simp [blend, denom]

private theorem blend_succ (m : ℤ) (k : ℕ) (s : ℂ) :
    blend m (k+1) 0 s = 2 * (s + k) / (s + 2 + m + 2 * k) * blend m k 0 s := by
  simp only [blend, Nat.add_zero, denom_succ, prod_range_succ, div_eq_mul_inv, mul_inv]
  ring

private theorem difference (m : ℤ) (k p : ℕ) {s : ℂ} (hs : s.im ≠ 0) :
    blend m (k+1) p s - blend m k p s = blend m k (p+1) s := by
  have hd := denom_ne m (k+p+1) hs
  rw [denom_succ, mul_ne_zero_iff] at hd
  rw [blend, blend, blend, show k+1+p = k+p+1 by omega, ← Nat.add_assoc,
    denom_succ, prod_range_succ, prod_range_succ]
  push_cast
  have hn := hd.2
  push_cast at hn
  field_simp [hd.1]
  ring

/-- Remove the translation by `a` from a family of moments, one factor at a time. -/
theorem translate {s : ℂ} (hs : s.im ≠ 0) (m : ℤ) (a C : ℂ) (f : ℕ → ℕ → ℂ)
    (step : ∀ k p, f k (p+1) = f (k+1) p - a * f k p)
    (base : ∀ k, f k 0 = C * a ^ k * blend m k 0 s) (p : ℕ) :
    f 0 p = C * a ^ p * blend m 0 p s := by
  suffices h : ∀ k, f k p = C * a ^ (k+p) * blend m k p s by simpa using h 0
  induction p with
  | zero => exact base
  | succ p ih =>
    intro k
    rw [step, ih, ih, ← difference m k p hs, show k+1+p = k+p+1 by omega, ← Nat.add_assoc, pow_succ]
    ring

private theorem blend_pair (m : ℤ) (p : ℕ) {s : ℂ} (hs : s.im ≠ 0) :
    blend m 0 p (-s) * blend m 0 p s = 1 := by
  have reflect (z : ℂ) : (∏ i ∈ range p, (z - 2 - m - 2 * i)) = (-1 : ℂ) ^ p * denom m p (-z) := by
    rw [show (-1 : ℂ) ^ p = ∏ _i ∈ range p, (-1 : ℂ) by simp, denom, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by ring
  have hn := denom_ne m p hs
  have hn' := denom_ne m p (s := -s) (by simpa using hs)
  simp only [blend, range_zero, prod_empty, one_mul, Nat.zero_add, reflect, neg_neg]
  rw [div_mul_div_comm, mul_mul_mul_comm, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul,
    mul_comm (denom m p s), div_self (mul_ne_zero hn' hn)]

/-- Product of the planar and angular moments for the translated rows. -/
def shifted (m : ℤ) (p q : ℕ) (s : ℂ) : ℂ :=
  4 * 2 ^ (p+q) * centered (m+p-q) (s+p+q+1) * momentScalar p q (s+p+q)

private theorem planar_step (p q : ℕ) (t : ℂ) :
    momentScalar (p+1) q (t+1) = (t-q) / (t+1) * momentScalar p q t := by
  rw [momentScalar, momentScalar, fall_shift (p+1), fall_shift p, add_sub_cancel_right,
    show t + 1 - q - 1 = t - q by ring, div_mul_div_comm]
  ring_nf

private theorem shift_left (m : ℤ) (p q : ℕ) {s : ℂ} (hs : 0 < s.re) (hn : s.im ≠ 0) :
    shifted m (p+1) q s = 2 * (s+p) / (s+2+m+2*p) * shifted m p q s := by
  let t := s + p + q
  have ht : 0 < (t+1).re := by simp [t]; positivity
  have ht' : t+1 ≠ 0 := ne_of_apply_ne Complex.re ht.ne'
  have hm : s+2+m+2*p ≠ 0 := fun h => hn (by simpa using congrArg Complex.im h)
  have hu := up (m+p-q) ht
  rw [show t+1+1+((m+(p : ℤ)-q : ℤ) : ℂ) = s+2+m+2*p by unfold t; push_cast; ring,
    mul_comm, ← eq_div_iff hm] at hu
  rw [shifted, shifted, show p+1+q = p+q+1 by omega, pow_succ, Nat.cast_succ, Nat.cast_succ,
    show m + ((p : ℤ)+1) - q = m + p - q + 1 by omega,
    show s + (p+1 : ℂ) + q = t+1 by unfold t; ring, hu, planar_step,
    show t - q = s + p by unfold t; ring]
  change _ = _ * (_ * centered _ (t+1) * momentScalar _ _ t)
  field_simp

private theorem shift_right (m : ℤ) (q : ℕ) {s : ℂ} (hs : 0 < s.re) (hn : s.im ≠ 0) :
    shifted m 0 (q+1) s = 2 * (s+q) / (s+2+(-m : ℤ)+2*q) * shifted m 0 q s := by
  have ht : 0 < (s+q+1).re := by simp; positivity
  have ht' : s+q+1 ≠ 0 := ne_of_apply_ne Complex.re ht.ne'
  have ht₀ : s+q ≠ 0 := fun h => hn (by simpa using congrArg Complex.im h)
  have hm : s+2+(-m : ℤ)+2*q ≠ 0 := fun h => hn (by simpa using congrArg Complex.im h)
  have hd := down (m-q) ht
  rw [show s+q+1+1-((m-(q : ℤ) : ℤ) : ℂ) = s+2+(-m : ℤ)+2*q by push_cast; ring,
    mul_comm, ← eq_div_iff hm] at hd
  simp only [shifted, zero_left, Nat.zero_add, Nat.cast_zero, add_zero, Nat.cast_succ,
    pow_succ, ← sub_sub, ← add_assoc, hd]
  field_simp

theorem shifted_eq {m : ℤ} {e : Fin 2} (he : Even (m + 1 - (e.val : ℤ)))
    (p q : ℕ) {s : ℂ} (hs : 0 < s.re) (hn : s.im ≠ 0) :
    shifted m p q s = constantMode m e s * blend m p 0 s * blend (-m) q 0 s := by
  induction p with
  | zero =>
    rw [blend_zero, mul_one]
    induction q with
    | zero =>
      rw [blend_zero, constantMode_eq he hs hn]
      simp only [shifted, zero_left, Nat.cast_zero, add_zero, sub_zero, pow_zero]
      ring
    | succ q ih => rw [shift_right m q hs hn, ih, blend_succ]; ring
  | succ p ih => rw [shift_left m p q hs hn, ih, blend_succ]; ring

/-- Multiplier on a polarized power with row degrees `p` and `q`. -/
def eigenvalue (m : ℤ) (e : Fin 2) (p q : ℕ) (s : ℂ) : ℂ :=
  constantMode m e s * blend m 0 p s * blend (-m) 0 q s

private theorem unshift {A : Type*} [CommRing A] [Algebra ℂ A] (L : A →ₗ[ℂ] ℂ) (u v : A)
    {s : ℂ} (hs : s.im ≠ 0) (m : ℤ) (a C : ℂ)
    (h : ∀ k, L ((u + algebraMap ℂ A a) ^ k * v) = C * a ^ k * blend m k 0 s) (p : ℕ) :
    L (u ^ p * v) = C * a ^ p * blend m 0 p s := by
  let f (k n : ℕ) := L ((u + algebraMap ℂ A a) ^ k * u ^ n * v)
  have step (k n : ℕ) : f k (n+1) = f (k+1) n - a * f k n := by
    unfold f
    rw [← smul_eq_mul a, ← map_smul, ← map_sub, Algebra.smul_def, pow_succ, pow_succ]
    congr 1
    ring
  simpa [f] using translate hs m a C f step (fun k => by simpa [f] using h k) p

/-- Binomial translation in both rows, valid for any linear moment functional. -/
theorem unshift_rows {A : Type*} [CommRing A] [Algebra ℂ A] (L : A →ₗ[ℂ] ℂ) (u v : A)
    {s : ℂ} (hs : s.im ≠ 0) (m : ℤ) (e : Fin 2) (a b : ℂ)
    (h : ∀ k l, L ((u + algebraMap ℂ A a) ^ k * (v + algebraMap ℂ A b) ^ l) =
      a ^ k * b ^ l * (constantMode m e s * blend m k 0 s * blend (-m) l 0 s)) (p q : ℕ) :
    L (u ^ p * v ^ q) = eigenvalue m e p q s * (a ^ p * b ^ q) := by
  have hl (l : ℕ) : L ((v + algebraMap ℂ A b) ^ l * u ^ p) =
      (constantMode m e s * a ^ p * blend m 0 p s) * b ^ l * blend (-m) l 0 s := by
    rw [mul_comm, unshift L u _ hs m a (constantMode m e s * b ^ l * blend (-m) l 0 s)]
    · ring
    · intro k
      rw [h]
      ring
  rw [mul_comm (u ^ p), unshift L v _ hs (-m) b _ hl, eigenvalue]
  ring

theorem opposite {m : ℤ} {e : Fin 2} (he : Even (m + 1 - (e.val : ℤ)))
    (p q : ℕ) {s : ℂ} (hs : s.im ≠ 0) :
    eigenvalue m e p q (-s) * eigenvalue m e p q s =
      (inducedPair m.natAbs (s / 2) * realPair e s)⁻¹ := by
  rw [eigenvalue, eigenvalue, mul_mul_mul_comm, blend_pair _ _ hs, mul_one,
    mul_mul_mul_comm, blend_pair _ _ hs, mul_one, constantMode_opposite he hs]

private theorem meromorphic_blend (m : ℤ) (p : ℕ) {s : ℂ} {g : ℂ → ℂ} (h : AnalyticAt ℂ g s) :
    MeromorphicAt (fun z => blend m 0 p (g z)) s := by
  simp only [blend, range_zero, prod_empty, one_mul, denom, Nat.zero_add]
  apply MeromorphicAt.div
  · exact (Finset.analyticAt_fun_prod _ fun i _ =>
      ((h.sub analyticAt_const).sub analyticAt_const).sub analyticAt_const).meromorphicAt
  · exact (Finset.analyticAt_fun_prod _ fun i _ =>
      ((h.add analyticAt_const).add analyticAt_const).add analyticAt_const).meromorphicAt

theorem meromorphic_eigenvalue (m : ℤ) (e : Fin 2) (p q : ℕ) {s : ℂ} {g : ℂ → ℂ}
    (h : AnalyticAt ℂ g s) : MeromorphicAt (fun z => eigenvalue m e p q (g z)) s :=
  ((meromorphic_constantMode m e h).mul (meromorphic_blend m p h)).mul (meromorphic_blend (-m) q h)

theorem continuous_eigenvalue (m : ℤ) (e : Fin 2) (p q : ℕ) {s : ℂ} (hs : s.im ≠ 0) :
    ContinuousAt (eigenvalue m e p q) s := by
  have h (l : ℤ) (n : ℕ) : ContinuousAt (blend l 0 n) s := by
    unfold blend
    refine ContinuousAt.div ?_ ?_ (denom_ne _ _ hs)
    · fun_prop
    · unfold denom; fun_prop
  exact ((continuous_constantMode m e hs).mul (h m p)).mul (h (-m) q)

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Heisenberg
