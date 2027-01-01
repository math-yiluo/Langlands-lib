import Langlands.Global.AdelicTruncatedEisensteinPairing
import Langlands.Analysis.BoundedExponentialPolynomial
import Mathlib.Analysis.Meromorphic.Order

/-! # Laplace poles of exponential polynomials -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

open Filter MeasureTheory Set Polynomial
open scoped Topology Classical
open Langlands.Global
namespace Langlands.Analysis

/-- A meromorphic continuation of a convergent integral on a right half-plane. -/
def IsHalfLineLaplaceContinuation (u : ℝ → ℂ) (L : ℂ → ℂ) : Prop :=
  Meromorphic L ∧ ∃ b : ℝ, ∀ w : ℂ, b < w.re →
    IntegrableOn (fun t : ℝ => Complex.exp (-w * t) * u t) (Ioi 0) ∧
    L w = ∫ t : ℝ in Ioi 0, Complex.exp (-w * t) * u t

/-- Equality in a right half-plane determines all meromorphic orders. -/
theorem IsHalfLineLaplaceContinuation.order_eq {u : ℝ → ℂ} {L M : ℂ → ℂ}
    (hL : IsHalfLineLaplaceContinuation u L) (hM : IsHalfLineLaplaceContinuation u M) (z : ℂ) :
    meromorphicOrderAt L z = meromorphicOrderAt M z := by
  obtain ⟨hL, a, ha⟩ := hL
  obtain ⟨hM, b, hb⟩ := hM
  let c : ℂ := ↑(max a b + 1)
  have hc : max a b < c.re := by simp [c]
  have h : meromorphicOrderAt (L - M) c = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    filter_upwards [(Complex.continuous_re.continuousWithinAt (x := c)).eventually
      (lt_mem_nhds hc)] with w hw
    have hw' : max a b < w.re := hw
    exact sub_eq_zero.mpr ((ha w ((le_max_left _ _).trans_lt hw')).2.trans
      (hb w ((le_max_right _ _).trans_lt hw')).2.symm)
  have hm : MeromorphicOn (L - M) univ := fun x _ => (hL x).sub (hM x)
  have he := hm.meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_univ
    (mem_univ c) (mem_univ z) h
  apply meromorphicOrderAt_congr
  filter_upwards [meromorphicOrderAt_eq_top_iff.mp he] with w hw
  exact sub_eq_zero.mp hw

private theorem laplaceMonomial {a : ℂ} (ha : 0 < a.re) (k : ℕ) :
    (∫ t : ℝ in Ioi 0, (t : ℂ)^k * Complex.exp (-a * t)) =
      (k.factorial : ℂ) / a ^ (k + 1) := by
  have h := integral_comp_neg_Iic 0 (fun t : ℝ => (t : ℂ)^k * Complex.exp (-a * t))
  have hneg (x : ℝ) : ((-x : ℝ) : ℂ) ^ k * Complex.exp (-a * ((-x : ℝ) : ℂ)) =
      (-1 : ℂ) ^ k * ((x : ℂ) ^ k * Complex.exp (a * x)) := by
    rw [Complex.ofReal_neg, neg_mul_neg, ← mul_assoc, ← mul_pow, neg_one_mul]
  simp only [neg_zero, hneg, integral_const_mul, integral_Iic_pow_mul_cexp ha] at h
  rw [← h, ← mul_div_assoc, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]

private theorem integrable_laplaceMonomial {a : ℂ} (ha : 0 < a.re) (k : ℕ) :
    IntegrableOn (fun t : ℝ => (t : ℂ)^k * Complex.exp (-a * t)) (Ioi 0) := by
  have hne : a ≠ 0 := fun h => ha.ne' (congrArg Complex.re h)
  by_contra h
  have he := laplaceMonomial ha k
  rw [integral_undef h] at he
  exact (div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
    (pow_ne_zero _ hne)) he.symm

/-- Principal part at `z` contributed by `exp (t*z) * p(t)`. -/
def laplacePrincipalPart (z : ℂ) (p : Polynomial ℂ) (w : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (p.natDegree + 1),
    (p.coeff k * (k.factorial : ℂ)) / (w - z) ^ (k + 1)

private theorem laplace_single {z w : ℂ} (h : z.re < w.re) (p : Polynomial ℂ) :
    IntegrableOn (fun t : ℝ => Complex.exp (-w * t) *
      (Complex.exp (t * z) * p.eval (t : ℂ))) (Ioi 0) ∧
    laplacePrincipalPart z p w = ∫ t : ℝ in Ioi 0, Complex.exp (-w * t) *
      (Complex.exp (t * z) * p.eval (t : ℂ)) := by
  have hpos : 0 < (w - z).re := sub_pos.mpr h
  let F (k : ℕ) (t : ℝ) := p.coeff k * ((t : ℂ)^k * Complex.exp (-(w - z) * t))
  have hF (k : ℕ) : IntegrableOn (F k) (Ioi 0) := (integrable_laplaceMonomial hpos k).const_mul _
  have he : (fun t : ℝ => Complex.exp (-w * t) * (Complex.exp (t * z) * p.eval (t : ℂ))) =
      fun t => ∑ k ∈ Finset.range (p.natDegree + 1), F k t := by
    funext t
    rw [← mul_assoc, ← Complex.exp_add, show -w * (t : ℂ) + t * z = -(w - z) * t by ring,
      Polynomial.eval_eq_sum_range, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by unfold F; ring
  rw [he]
  refine ⟨integrable_finsetSum _ fun k _ => hF k, ?_⟩
  rw [integral_finsetSum _ (fun k _ => hF k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold F
  rw [integral_const_mul, laplaceMonomial hpos, mul_div_assoc]

/-- The rational continuation written as a sum of principal parts at distinct rates. -/
def expPolynomialLaplace (r : Finset ℂ) (p : ℂ → Polynomial ℂ) (w : ℂ) : ℂ :=
  ∑ z ∈ r, laplacePrincipalPart z (p z) w

private theorem meromorphic_principalPart (z : ℂ) (p : Polynomial ℂ) :
    Meromorphic (laplacePrincipalPart z p) := by
  intro w
  unfold laplacePrincipalPart
  fun_prop

theorem expPolynomialLaplace.continuation (r : Finset ℂ) (p : ℂ → Polynomial ℂ) :
    IsHalfLineLaplaceContinuation (expPolynomial r id p) (expPolynomialLaplace r p) := by
  obtain ⟨b, hb⟩ := (r.finite_toSet.image Complex.re).bddAbove
  refine ⟨fun w => MeromorphicAt.fun_sum (fun z _ => meromorphic_principalPart z (p z) w),
    b, fun w hw => ?_⟩
  have h (z : ℂ) (hz : z ∈ r) := laplace_single (w := w)
    (lt_of_le_of_lt (hb (mem_image_of_mem Complex.re hz)) hw) (p z)
  simp only [expPolynomial, id_eq, Finset.mul_sum]
  refine ⟨integrable_finsetSum _ fun z hz => (h z hz).1, ?_⟩
  rw [integral_finsetSum _ (fun z hz => (h z hz).1)]
  exact Finset.sum_congr rfl fun z hz => (h z hz).2

/-- Multiplying by the highest denominator power leaves the leading coefficient
multiplied by a nonzero factorial at the center. -/
theorem laplacePrincipalPart.order (z : ℂ) {p : Polynomial ℂ} (hp : p ≠ 0) :
    meromorphicOrderAt (laplacePrincipalPart z p) z =
      ((-((p.natDegree + 1 : ℕ) : ℤ) : ℤ) : WithTop ℤ) := by
  let n := p.natDegree
  let a (k : ℕ) := p.coeff k * (k.factorial : ℂ)
  let g (w : ℂ) := ∑ k ∈ Finset.range (n + 1), a k * (w - z) ^ (n - k)
  have hg : AnalyticAt ℂ g z := by unfold g; fun_prop
  have hzero : g z ≠ 0 := by
    have he : g z = a n := by
      unfold g
      rw [Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr (Nat.lt_succ_self _))]
      · simp
      intro k hk hkn
      have hlt := lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) hkn
      simp [Nat.sub_pos_of_lt hlt |>.ne']
    rw [he]
    exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp)
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  refine (meromorphicOrderAt_eq_int_iff (meromorphic_principalPart z p z)).mpr ⟨g, hg, hzero, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hne : w - z ≠ 0 := sub_ne_zero.mpr hw
  rw [smul_eq_mul, zpow_neg, zpow_natCast]
  unfold g laplacePrincipalPart
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  change a k / (w - z) ^ (k + 1) = ((w - z) ^ (n + 1))⁻¹ * (a k * (w - z) ^ (n - k))
  rw [← div_eq_inv_mul, div_eq_div_iff (pow_ne_zero _ hne) (pow_ne_zero _ hne),
    mul_assoc (a k) ((w - z) ^ (n - k)), ← pow_add, show n - k + (k + 1) = n + 1 by omega]

/-- At a given rate, every other term is holomorphic. -/
theorem expPolynomialLaplace.order {r : Finset ℂ} {p : ℂ → Polynomial ℂ} {z : ℂ}
    (hz : z ∈ r) (hp : p z ≠ 0) :
    meromorphicOrderAt (expPolynomialLaplace r p) z =
      ((-(((p z).natDegree + 1 : ℕ) : ℤ) : ℤ) : WithTop ℤ) := by
  let g (w : ℂ) := ∑ y ∈ r.erase z, laplacePrincipalPart y (p y) w
  have hg : AnalyticAt ℂ g z := by
    refine Finset.analyticAt_fun_sum _ fun y hy => ?_
    have hne := sub_ne_zero.mpr (Finset.mem_erase.mp hy).1.symm
    unfold laplacePrincipalPart
    exact Finset.analyticAt_fun_sum _ fun k _ => analyticAt_const.div
      ((analyticAt_id.sub analyticAt_const).pow _) (pow_ne_zero _ hne)
  have he : expPolynomialLaplace r p = laplacePrincipalPart z (p z) + g := by
    funext w
    exact (Finset.add_sum_erase _ (fun y => laplacePrincipalPart y (p y) w) hz).symm
  rw [he, meromorphicOrderAt_add_eq_left_of_lt hg.meromorphicAt, laplacePrincipalPart.order z hp]
  rw [laplacePrincipalPart.order z hp]
  apply lt_of_lt_of_le _ hg.meromorphicOrderAt_nonneg
  exact WithTop.coe_lt_coe.mpr (neg_neg_of_pos (by positivity))

/-- A nonzero polynomial coefficient produces a pole of order exactly degree plus one
in any meromorphic continuation of the positive half-line Laplace transform. -/
theorem IsHalfLineLaplaceContinuation.order_of_expPolynomial {u : ℝ → ℂ} {L : ℂ → ℂ}
    (hL : IsHalfLineLaplaceContinuation u L) {r : Finset ℂ} {p : ℂ → Polynomial ℂ}
    (he : ∀ t : ℝ, u t = expPolynomial r id p t) {z : ℂ} (hz : z ∈ r) (hp : p z ≠ 0) :
    meromorphicOrderAt L z = ((-(((p z).natDegree + 1 : ℕ) : ℤ) : ℤ) : WithTop ℤ) := by
  rw [funext he] at hL
  exact (hL.order_eq (expPolynomialLaplace.continuation r p) z).trans
    (expPolynomialLaplace.order hz hp)

end Langlands.Analysis
