import Langlands.Endoscopy.CoTempered.SegmentZeta
import Langlands.Endoscopy.CoTempered.RawZetaProof
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Telescoping a string of twists in the modified gamma quotient -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Parameter Filter
open scoped _root_.Topology

namespace SegmentCalculation

variable {q : ℝ} {z : ℂ}

private theorem root_ne (hq : 1 < q) : (Real.sqrt q : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (zero_lt_one.trans hq)).ne'

private def weight (a : ℤ) (d i : ℕ) : ℤ := -(a + (2 * (i : ℤ) + 1 - (d : ℤ)))

private def euler (q : ℝ) (z : ℂ) (a : ℤ) (d i : ℕ) (s : ℂ) : ℂ :=
  1 - z * (Real.sqrt q : ℂ) ^ weight a d i * Complex.exp (-s * Real.log q)

private theorem single (hq : 1 < q) (z : ℂ) (a : ℤ) (d i : ℕ) (s : ℂ) :
    blockTerm q (z * (Real.sqrt q : ℂ) ^ weight a d i) 1 s =
      euler q z a d i s / euler q z a d (i+1) s := by
  have hw : weight a d (i+1) = weight a d i - (↑(1+1 : ℕ) : ℤ) := by unfold weight; omega
  simp only [blockTerm, euler, Nat.sub_self, pow_zero, div_one, one_mul, hw,
    zpow_sub₀ (root_ne hq), zpow_natCast]
  rw [← mul_div_assoc, div_mul_eq_mul_div]

private theorem telescope (hq : 1 < q) (z : ℂ) (a : ℤ) (d j : ℕ) :
    ∀ᶠ s : ℂ in 𝓝[≠] 0,
      (∏ i ∈ Finset.range j, blockTerm q (z * (Real.sqrt q : ℂ) ^ weight a d i) 1 s) =
        euler q z a d 0 s / euler q z a d j s := by
  induction j with
  | zero =>
    filter_upwards [euler_eventually_ne hq (z * (Real.sqrt q : ℂ) ^ weight a d 0)] with s hs
    rw [Finset.prod_range_zero, div_self (show euler q z a d 0 s ≠ 0 from hs)]
  | succ j ih =>
    filter_upwards [ih, euler_eventually_ne hq (z * (Real.sqrt q : ℂ) ^ weight a d j)] with s h hs
    rw [Finset.prod_range_succ, h, single hq, div_mul_div_cancel₀ (show euler q z a d j s ≠ 0 from hs)]

private theorem left (hq : 1 < q) (z : ℂ) (a : ℤ) (d : ℕ) (hd : 0 < d) (s : ℂ) :
    euler q z a d 0 s = 1 - z * Complex.exp (-s * Real.log q) *
      ((Real.sqrt q : ℂ) ^ (d - 1) / (Real.sqrt q : ℂ) ^ a) := by
  have hw : weight a d 0 = (↑(d-1) : ℤ) - a := by unfold weight; omega
  rw [euler, hw, zpow_sub₀ (root_ne hq), zpow_natCast, mul_right_comm]

private theorem right (hq : 1 < q) (z : ℂ) (a : ℤ) (d : ℕ) (s : ℂ) :
    euler q z a d d s = 1 - z * (Real.sqrt q : ℂ) ^ (-a) * Complex.exp (-s * Real.log q) /
      (Real.sqrt q : ℂ) ^ (d + 1) := by
  have hw : weight a d d = -a - (↑(d+1) : ℤ) := by unfold weight; omega
  rw [euler, hw, zpow_sub₀ (root_ne hq), zpow_natCast, ← mul_div_assoc, div_mul_eq_mul_div]

private theorem ratio (R A B z T D C : ℂ) (k : ℕ) (hD : D ≠ 0) :
    C / D / ((-(R * T * (z * A⁻¹))) ^ k * (1 - z * A⁻¹ * T / B) / D) =
      (-A / (R * z * T)) ^ k * C / (1 - z * T / (A * B)) := by
  have he : (-(R * T * (z * A⁻¹)))⁻¹ = -A / (R * z * T) := by
    simp only [inv_neg, mul_inv, inv_inv, div_eq_mul_inv]
    ring
  have hf : z * A⁻¹ * T / B = z * T / (A * B) := by
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [div_div_div_cancel_right₀ hD, hf, div_mul_eq_div_div, div_eq_mul_inv C,
    ← inv_pow, he, mul_comm C]

end SegmentCalculation

open SegmentCalculation

theorem blockTerm_ne {q : ℝ} (hq : 1 < q) (z : ℂ) (hz : z ≠ 0) (d : ℕ) :
    ∀ᶠ s : ℂ in 𝓝[≠] 0, blockTerm q z d s ≠ 0 := by
  filter_upwards [euler_eventually_ne hq (z / (Real.sqrt q : ℂ) ^ (d-1)),
    euler_eventually_ne hq (z / (Real.sqrt q : ℂ) ^ (d+1))] with s hn hd
  simp only [div_mul_eq_mul_div] at hn hd
  exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr
    (mul_ne_zero (mul_ne_zero (root_ne hq) (Complex.exp_ne_zero _)) hz))) hn) hd

theorem segmentZeta : SegmentZetaStatement := by
  intro q z a d hq hz hd
  let R := (Real.sqrt q : ℂ)
  have hz' := mul_ne_zero hz (zpow_ne_zero (-a) (root_ne hq))
  filter_upwards [blockTerm_ne hq _ hz' d, telescope hq z a d d,
    euler_eventually_ne hq (z * R ^ weight a d d)] with s hn ht hD
  refine ⟨hn, ?_⟩
  change (∏ i ∈ Finset.range d, blockTerm q (z * R ^ weight a d i) 1 s) /
    blockTerm q (z * R ^ (-a)) d s = _
  change euler q z a d d s ≠ 0 at hD
  rw [right hq] at hD
  rw [ht, left hq _ _ _ hd, right hq, blockTerm, rawZetaTerm]
  simp only [R, zpow_neg] at hD ⊢
  exact ratio _ _ _ _ _ _ _ _ hD

end Langlands.Endoscopy.CoTempered
