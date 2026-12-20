import Langlands.Endoscopy.CoTempered.RawZeta
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Cancellation for segment quotients -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Filter
open scoped Topology

variable {q : ℝ}

/-- No elementary Euler factor vanishes sufficiently close to zero off the origin. -/
theorem euler_eventually_ne (hq : 1 < q) (c : ℂ) :
    ∀ᶠ s : ℂ in 𝓝[≠] 0, 1 - c * Complex.exp (-s * Real.log q) ≠ 0 := by
  have ht := (((hasDerivAt_id' (0 : ℂ)).neg.mul_const (Real.log q : ℂ)).cexp)
  by_cases hc : c = 1
  · have hl : (Real.log q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_pos hq).ne'
    have h : ∀ᶠ s : ℂ in 𝓝[≠] 0, Complex.exp (-s * Real.log q) ≠ 1 := by
      simpa using ht.eventually_ne (by simp [hl])
    filter_upwards [h] with s hs
    rw [hc, one_mul]
    exact sub_ne_zero.mpr hs.symm
  · have h : ContinuousAt (fun s : ℂ => 1 - c * Complex.exp (-s * Real.log q)) 0 :=
      continuousAt_const.sub (continuousAt_const.mul ht.continuousAt)
    exact (h.eventually_ne (by simp [sub_ne_zero.mpr (Ne.symm hc)])).filter_mono nhdsWithin_le_nhds

private theorem root_nonzero (hq : 1 < q) : (Real.sqrt q : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (zero_lt_one.trans hq)).ne'

theorem rawZetaTerm_ne (hq : 1 < q) (z : ℂ) (a : ℤ) (d : ℕ) (hz : z ≠ 0) :
    ∀ᶠ s : ℂ in 𝓝[≠] 0, rawZetaTerm q z a d s ≠ 0 := by
  let R : ℂ := Real.sqrt q
  let A := R ^ a
  let B := R ^ (d - 1)
  have hr : R ≠ 0 := root_nonzero hq
  filter_upwards [euler_eventually_ne hq (z * (B / A)),
    euler_eventually_ne hq (z / (A * B))] with s hn hd
  let T := Complex.exp (-s * Real.log q)
  change (-A / (R * z * T)) ^ (d - 1) * (1 - z * T * (B / A)) / (1 - z * T / (A * B)) ≠ 0
  rw [mul_right_comm z T (B / A), mul_div_right_comm z T (A * B)]
  exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (div_ne_zero (neg_ne_zero.mpr
    (zpow_ne_zero _ hr)) (mul_ne_zero (mul_ne_zero hr hz) (Complex.exp_ne_zero _)))) hn) hd

private theorem replace_aux (A Y C D : ℂ) (hA : A ≠ 0) (hY : Y ≠ 0) (y : ℕ) :
    ((-A / D) ^ 0 * (1 - C * (1 / A)) / (1 - C / (A * 1))) *
        ((-A / D) ^ (2 * y) * (1 - C * (Y ^ 2 / A)) / (1 - C / (A * Y ^ 2))) =
      ((-(A * Y) / D) ^ y * (1 - C * (Y / (A * Y))) / (1 - C / (A * Y * Y))) *
        ((-(A / Y) / D) ^ y * (1 - C * (Y / (A / Y))) / (1 - C / (A / Y * Y))) := by
  have hp : (-(A * Y) / D) ^ y * (-(A / Y) / D) ^ y = (-A / D) ^ (2 * y) := by
    rw [← mul_pow, pow_mul, sq, div_mul_div_comm, div_mul_div_comm,
      neg_mul_neg, neg_mul_neg, show A * Y * (A / Y) = A * A by field_simp]
  rw [show Y / (A * Y) = 1 / A by field_simp, show Y / (A / Y) = Y ^ 2 / A by field_simp,
    div_mul_cancel₀ _ hY, show A * Y * Y = A * Y ^ 2 by ring, mul_one, ← hp, pow_zero]
  ring

theorem rawZetaTerm_replace (hq : 1 < q) (z : ℂ) (a : ℤ) (y : ℕ) (s : ℂ) :
    rawZetaTerm q z a 1 s * rawZetaTerm q z a (2*y+1) s =
      rawZetaTerm q z (a+y) (y+1) s * rawZetaTerm q z (a-y) (y+1) s := by
  have hr := root_nonzero hq
  simp only [rawZetaTerm, Nat.sub_self, Nat.add_sub_cancel, zpow_add₀ hr, zpow_sub₀ hr,
    zpow_natCast, pow_zero, show (Real.sqrt q : ℂ) ^ (2 * y) = ((Real.sqrt q : ℂ)^y)^2 by
      rw [mul_comm 2 y, pow_mul]]
  simpa only [pow_zero] using replace_aux _ _ (z * Complex.exp (-s * Real.log q))
    ((Real.sqrt q : ℂ) * z * Complex.exp (-s * Real.log q)) (zpow_ne_zero a hr) (pow_ne_zero y hr) y

private theorem reflect_one (q : ℝ) (z : ℂ) (n d : ℕ) (s : ℂ) :
    (∏ i ∈ Finset.range n, rawZetaTerm q z (2 * (i : ℤ) + 1 - (n : ℤ)) d s) =
      ∏ i ∈ Finset.range n, zetaTerm q z (2 * (i : ℤ) + 1 - (n : ℤ)) d s := by
  let R : ℂ := Real.sqrt q
  let A (i : ℕ) := R ^ (2 * (i : ℤ) + 1 - (n : ℤ))
  let B := R ^ (d - 1)
  let T := Complex.exp (-s * Real.log q)
  let f (i : ℕ) := 1 - z * T / (A i * B)
  simp only [rawZetaTerm, zetaTerm, Finset.prod_div_distrib]
  congr 1
  refine (Finset.prod_range_reflect f n).symm.trans (Finset.prod_congr rfl ?_)
  intro i hi
  have ha : A (n - 1 - i) = (A i)⁻¹ := by
    unfold A
    rw [Finset.mem_range] at hi
    rw [show (2 * (↑(n-1-i) : ℤ) + 1 - (n : ℤ)) = -(2 * (i : ℤ) + 1 - (n : ℤ)) by omega,
      zpow_neg]
  change 1 - z * T / (A (n - 1 - i) * B) = 1 - z * T * (A i / B)
  rw [ha, div_eq_mul_inv, mul_inv, inv_inv, ← div_eq_mul_inv]

theorem rawZetaTerm_product (q : ℝ) (X : Multiset ℂ) (n d : ℕ) (s : ℂ) :
    (∏ i ∈ Finset.range n,
      (X.map fun z => rawZetaTerm q z (2 * (i : ℤ) + 1 - (n : ℤ)) d s).prod) =
      zetaBlock q X n d s := by
  unfold zetaBlock
  induction X using Multiset.induction_on with
  | empty => simp
  | cons z X ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Finset.prod_mul_distrib,
      reflect_one q, ih]

/-- Replacing two strings and reflecting their weights in §7.3. -/
theorem rawZeta : RawZetaStatement := by
  intro q hq
  exact ⟨rawZetaTerm_ne hq, rawZetaTerm_replace hq, rawZetaTerm_product q⟩

end Langlands.Endoscopy.CoTempered
