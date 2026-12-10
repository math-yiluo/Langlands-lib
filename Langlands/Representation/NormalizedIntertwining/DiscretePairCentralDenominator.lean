import Langlands.Representation.RankinSelberg.SpectralRescaling
import Mathlib.Algebra.Ring.GeomSum

/-!
# Central denominator for a pair of segments
-/

noncomputable section

set_option autoImplicit false

open scoped BigOperators Polynomial
open Polynomial

namespace Langlands.NormalizedIntertwining

open RankinSelberg

private def centralGradeFactor (q d : ℕ) (h : ℝ) (i : ℕ) (a : ℂ) : ℂ[X] :=
  1 - C a * (X * C (spectralPoint q ((h - (i : ℝ) : ℝ) : ℂ))) ^ (d * (i + 1))

/-- Polynomial obtained from the ratios of the central scalars in the
non-open grades to the scalar on the open grade. Here `d` is the cuspidal
rank, `k` the shorter length and `h` the sum of the half-length shifts. -/
def discretePairCentralDenominator (q d k : ℕ) (h : ℝ) (a : Fin k → ℂ) : ℂ[X] :=
  ∏ i : Fin k, centralGradeFactor q d h i (a i)

theorem discretePairCentralDenominator_eval {q : ℕ} (hq : 1 < q) (d k : ℕ)
    (h : ℝ) (a : Fin k → ℂ) (z : ℂ) :
    (discretePairCentralDenominator q d k h a).eval (spectralPoint q z) =
      ∏ i : Fin k, (1 - a i * spectralPoint q (z + ((h - (i : ℕ) : ℝ) : ℂ)) ^
        (d * ((i : ℕ) + 1))) := by
  have hpoint (i : ℕ) : spectralPoint q (z + ((h - (i : ℝ) : ℝ) : ℂ)) =
      spectralPoint q z * spectralPoint q ((h - (i : ℝ) : ℝ) : ℂ) := by
    rw [spectralPoint_add hq, mul_comm]
  simp only [discretePairCentralDenominator, centralGradeFactor, eval_prod, eval_sub, eval_one,
    eval_mul, eval_C, eval_pow, eval_X, hpoint]

private theorem re_eq_of_centralGradeFactor_eval_zero {q d i : ℕ}
    (hq : 1 < q) (hd : 0 < d) {h : ℝ} {a z : ℂ} (ha : ‖a‖ = 1)
    (he : (centralGradeFactor q d h i a).eval (spectralPoint q z) = 0) :
    z.re = (i : ℝ) - h := by
  simp only [centralGradeFactor, eval_sub, eval_one, eval_mul, eval_C, eval_pow, eval_X,
    sub_eq_zero] at he
  rw [mul_comm (spectralPoint q z), ← spectralPoint_add hq] at he
  have hn := congrArg (fun u : ℂ => ‖u‖) he.symm
  have hq₀ : 0 < q := lt_trans Nat.zero_lt_one hq
  rw [norm_mul, ha, one_mul, norm_pow, spectralPoint, Complex.norm_natCast_cpow_of_pos hq₀,
    Complex.neg_re, Complex.add_re, Complex.ofReal_re, norm_one,
    ← Real.rpow_mul_natCast (Nat.cast_nonneg q)] at hn
  have ht := (Real.strictMono_rpow_of_base_gt_one (show (1 : ℝ) < q by exact_mod_cast hq)).injective
    (hn.trans (Real.rpow_zero (q : ℝ)).symm)
  have hpow : (0 : ℝ) < ((d * (i + 1) : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hd (by omega)
  have hre := (mul_eq_zero.mp ht).resolve_right hpow.ne'
  linarith

private theorem exists_centralGradeFactor_cofactor (q d i : ℕ) (hd : 0 < d)
    (h : ℝ) (a : ℂ) {x : ℂ} (hx : x ≠ 0)
    (he : (centralGradeFactor q d h i a).eval x = 0) :
    ∃ B : ℂ[X], B.eval x ≠ 0 ∧ centralGradeFactor q d h i a = (1 - C x⁻¹ * X) * B := by
  let e := d * (i + 1)
  let b := spectralPoint q ((h - (i : ℝ) : ℝ) : ℂ)
  have hb : (x * b) ^ e * a = 1 := by
    simp only [centralGradeFactor, eval_sub, eval_one, eval_mul, eval_C, eval_pow, eval_X,
      sub_eq_zero] at he
    simpa only [e, b, mul_comm a] using he.symm
  have hcoeff : a * b ^ e = (x⁻¹) ^ e := by
    have hc : x ^ e * (a * b ^ e) = 1 := by
      rw [mul_pow] at hb
      simpa only [mul_assoc, mul_comm a] using hb
    apply mul_left_cancel₀ (pow_ne_zero e hx)
    rw [hc, ← mul_pow, mul_inv_cancel₀ hx, one_pow]
  have hfactor : centralGradeFactor q d h i a = 1 - (C x⁻¹ * X) ^ e := by
    change 1 - C a * (X * C b) ^ e = 1 - (C x⁻¹ * X) ^ e
    simp only [mul_pow, ← map_pow]
    congr 1
    calc
      C a * (X ^ e * C (b ^ e)) = C (a * b ^ e) * X ^ e := by rw [map_mul]; ring
      _ = _ := by rw [hcoeff]
  refine ⟨∑ j ∈ Finset.range e, (C x⁻¹ * X) ^ j, ?_, ?_⟩
  · rw [eval_finsetSum]
    simp only [eval_pow, eval_mul, eval_C, eval_X, inv_mul_cancel₀ hx, one_pow,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact Nat.cast_ne_zero.mpr (Nat.mul_pos hd (by omega)).ne'
  · rw [hfactor, mul_neg_geom_sum]

/-- A zero of the central denominator comes from one grade, lies on that
grade's real-part line, and is a simple root in the spectral variable. -/
def DiscretePairCentralDenominatorStatement : Prop :=
  ∀ (q d k : ℕ), 1 < q → 0 < d → ∀ (h : ℝ) (a : Fin k → ℂ),
    (∀ i, ‖a i‖ = 1) → ∀ z : ℂ,
      let x := spectralPoint q z
      let D := discretePairCentralDenominator q d k h a
      D.eval x = 0 →
        ∃ (i : Fin k) (B : ℂ[X]), z.re = (i : ℕ) - h ∧ B.eval x ≠ 0 ∧
          D = (1 - C x⁻¹ * X) * B

theorem discretePairCentralDenominator_simple : DiscretePairCentralDenominatorStatement := by
  classical
  intro q d k hq hd h a ha z x D hD
  let f (i : Fin k) := centralGradeFactor q d h i (a i)
  have hD' : ∏ i : Fin k, (f i).eval x = 0 := by
    simpa only [D, discretePairCentralDenominator, eval_prod, f] using hD
  obtain ⟨i, hi⟩ := Finset.prod_eq_zero_iff.mp hD'
  have hz := re_eq_of_centralGradeFactor_eval_zero hq hd (ha i) hi.2
  have hothers (j : Fin k) (hj : j ∈ Finset.univ.erase i) : (f j).eval x ≠ 0 := by
    intro hzero
    have hz' := re_eq_of_centralGradeFactor_eval_zero hq hd (ha j) hzero
    have he : ((j : ℕ) : ℝ) = ((i : ℕ) : ℝ) := by linarith
    exact (Finset.ne_of_mem_erase hj) (Fin.ext (by exact_mod_cast he))
  obtain ⟨B, hB, hfac⟩ := exists_centralGradeFactor_cofactor q d i hd h (a i) (x := x)
    (spectralShiftUnit q hq z).ne_zero hi.2
  refine ⟨i, B * ∏ j ∈ Finset.univ.erase i, f j, hz, ?_, ?_⟩
  · rw [eval_mul, eval_prod]
    exact mul_ne_zero hB (Finset.prod_ne_zero_iff.mpr hothers)
  · change ∏ j : Fin k, f j = _
    rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i), show f i = _ from hfac,
      mul_assoc]

end Langlands.NormalizedIntertwining
