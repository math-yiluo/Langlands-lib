import Langlands.Analysis.Meromorphic.TruncatedMellinNumerator
import Mathlib.Analysis.Calculus.Taylor

/-! # Derivative bounds for a truncated Mellin numerator -/

open Filter MeasureTheory Set
open scoped BigOperators Nat

noncomputable section

namespace Langlands.TruncatedMellin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {N : ℕ} {f : ℝ → E} {a : Fin N → E} {C : ℝ} {s : ℂ}

/-- The order bound at zero gives an explicit norm bound for the remainder integral. -/
theorem norm_mellin_remainder_le
    (hbound : ∀ t ∈ Ioc (0 : ℝ) 1, ‖remainder f a t‖ ≤ C * t ^ N)
    (hs : -(N : ℝ) < s.re) :
    ‖mellin (remainder f a) s‖ ≤ C / (s.re + (N : ℝ)) := by
  let q : ℝ := s.re + (N : ℝ) - 1
  have hq : -1 < q := by dsimp [q]; linarith
  have hq' : 0 < q + 1 := by linarith
  have hp : IntegrableOn (fun t : ℝ => t ^ q) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (intervalIntegral.intervalIntegrable_rpow' hq)
  have heq : mellin (remainder f a) s =
      ∫ t : ℝ in Ioc 0 1, (t : ℂ) ^ (s - 1) • (f t - ∑ j : Fin N, (t : ℂ) ^ j.val • a j) := by
    simp_rw [mellin, remainder, ← Set.indicator_smul, integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self]
  rw [heq]
  calc
    _ ≤ ∫ t : ℝ in Ioc 0 1, C * t ^ q := by
      refine norm_integral_le_of_norm_le (hp.const_mul C) ?_
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
      have ht' : 0 < t := ht.1
      have hb := hbound t ht
      simp only [remainder, indicator_of_mem ht] at hb
      rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht', Complex.sub_re, Complex.one_re]
      calc
        _ ≤ t ^ (s.re - 1) * (C * t ^ N) :=
          mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg ht'.le _)
        _ = C * t ^ q := by
          rw [← Real.rpow_natCast, mul_left_comm, ← Real.rpow_add ht']
          congr 2
          dsimp [q]
          ring
    _ = _ := by
      rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
        integral_rpow (Or.inl hq), Real.one_rpow, Real.zero_rpow hq'.ne', sub_zero]
      rw [one_div, ← div_eq_mul_inv]
      congr 1
      dsimp [q]
      ring

/-- The truncated Mellin numerator is bounded by the remainder and its Taylor coefficients. -/
theorem norm_numerator_le_of_bounds
    (hbound : ∀ t ∈ Ioc (0 : ℝ) 1, ‖remainder f a t‖ ≤ C * t ^ N)
    (hs : -(N : ℝ) < s.re) :
    ‖numerator f a s‖ ≤ ‖denominator N s‖ * (C / (s.re + (N : ℝ))) +
      ∑ j : Fin N, ‖∏ i ∈ Finset.univ.erase j, (s + (i.val : ℂ))‖ * ‖a j‖ := by
  unfold numerator
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_mellin_remainder_le hbound hs) (norm_nonneg _)
  · simpa only [norm_smul] using norm_sum_le Finset.univ
      (fun j : Fin N => (∏ i ∈ Finset.univ.erase j, (s + (Fin.val i : ℂ))) • a j)

/-- Taylor coefficients at `0` computed using derivatives within `[0, 1]`. -/
def taylorCoefficients (N : ℕ) (f : ℝ → E) (j : Fin N) : E :=
  ((j.val ! : ℝ)⁻¹) • iteratedDerivWithin j.val f (Icc 0 1) 0

private theorem remainder_taylor (n : ℕ) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    remainder f (taylorCoefficients (n + 1) f) t =
      f t - taylorWithinEval f n (Icc 0 1) 0 t := by
  rw [remainder, indicator_of_mem ht, taylor_within_apply, ← Fin.sum_univ_eq_sum_range]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [taylorCoefficients, ← Complex.ofReal_pow, Complex.coe_smul, smul_smul, sub_zero, mul_comm]

private theorem taylor_locallyIntegrable (n : ℕ) (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    LocallyIntegrableOn (remainder f (taylorCoefficients (n + 1) f)) (Ioi 0) := by
  have hpoly : Continuous (fun t : ℝ =>
      ∑ j : Fin (n + 1), (t : ℂ) ^ j.val • taylorCoefficients (n + 1) f j) := by fun_prop
  have hcont := hf.sub hpoly.continuousOn
  exact ((integrable_indicator_iff measurableSet_Ioc).2
    ((hcont.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)).integrableOn.locallyIntegrableOn

private theorem taylor_remainder_bound (n : ℕ) (hf : ContDiffOn ℝ (n + 1) f (Icc (0 : ℝ) 1))
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin (n + 1) f (Icc 0 1) t‖ ≤ C)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    ‖remainder f (taylorCoefficients (n + 1) f) t‖ ≤ C * t ^ (n + 1) := by
  have hC₀ := (norm_nonneg _).trans (hC 0 (left_mem_Icc.mpr zero_le_one))
  have hfact : (1 : ℝ) ≤ n ! := by exact_mod_cast Nat.factorial_pos n
  rw [remainder_taylor n ht]
  calc
    _ ≤ C * t ^ (n + 1) / n ! := by
      simpa only [sub_zero] using
        taylor_mean_remainder_bound zero_le_one hf (Ioc_subset_Icc_self ht) hC
    _ ≤ C * t ^ (n + 1) := div_le_self (mul_nonneg hC₀ (pow_nonneg ht.1.le _)) hfact

/-- Subtracting the Taylor polynomial of a `C^(n+1)` amplitude gives a holomorphic numerator. -/
theorem differentiableOn_numerator_taylor (n : ℕ)
    (hf : ContDiffOn ℝ (n + 1) f (Icc (0 : ℝ) 1)) :
    DifferentiableOn ℂ (numerator f (taylorCoefficients (n + 1) f))
      {s | -((n + 1 : ℕ) : ℝ) < s.re} := by
  obtain ⟨C, hC⟩ :=
    isCompact_Icc.bddAbove_image (hf.continuousOn_iteratedDerivWithin le_rfl
      (uniqueDiffOn_Icc (show (0 : ℝ) < 1 by norm_num))).norm
  exact differentiableOn_numerator (taylor_locallyIntegrable n hf.continuousOn)
    fun t ht => taylor_remainder_bound n hf (fun x hx => hC (mem_image_of_mem _ hx)) ht

/-- The Taylor numerator agrees with the original integral after multiplication by the pole factors. -/
theorem numerator_taylor_eq_smul_mellin [CompleteSpace E] (n : ℕ)
    (hf : ContDiffOn ℝ (n + 1) f (Icc (0 : ℝ) 1)) (hs : 0 < s.re) :
    numerator f (taylorCoefficients (n + 1) f) s =
      denominator (n + 1) s • mellin ((Ioc 0 1).indicator f) s := by
  obtain ⟨C, hC⟩ :=
    isCompact_Icc.bddAbove_image (hf.continuousOn_iteratedDerivWithin le_rfl
      (uniqueDiffOn_Icc (show (0 : ℝ) < 1 by norm_num))).norm
  exact numerator_eq_smul_mellin (taylor_locallyIntegrable n hf.continuousOn)
    (fun t ht => taylor_remainder_bound n hf (fun x hx => hC (mem_image_of_mem _ hx)) ht) hs

/-- On a compact subset of the continuation half-plane, the numerator is bounded by a
constant times a common bound for the derivatives of the amplitude through order `n+1`. -/
theorem norm_numerator_taylor_le_on_compact (n : ℕ) {S : Set ℂ} (hS : IsCompact S)
    (hhalf : S ⊆ {s | -((n + 1 : ℕ) : ℝ) < s.re}) :
    ∃ M : ℝ, ∀ (f : ℝ → E) (B : ℝ), ContDiffOn ℝ (n + 1) f (Icc (0 : ℝ) 1) →
      (∀ j ≤ n + 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin j f (Icc 0 1) t‖ ≤ B) →
      ∀ s ∈ S, ‖numerator f (taylorCoefficients (n + 1) f) s‖ ≤ M * B := by
  let q (s : ℂ) : ℝ := ‖denominator (n + 1) s‖ / (s.re + ((n + 1 : ℕ) : ℝ)) +
    ∑ j : Fin (n + 1), ‖∏ i ∈ Finset.univ.erase j, (s + (Fin.val i : ℂ))‖
  have hq : ContinuousOn q S := by
    have hden : Continuous (denominator (n + 1)) := by unfold denominator; fun_prop
    have hsum : Continuous (fun s : ℂ =>
        ∑ j : Fin (n + 1), ‖∏ i ∈ Finset.univ.erase j, (s + (Fin.val i : ℂ))‖) := by
      fun_prop
    refine (hden.norm.continuousOn.div (by fun_prop) fun s hs => ?_).add hsum.continuousOn
    have hs' : -((n + 1 : ℕ) : ℝ) < s.re := hhalf hs
    exact (show 0 < s.re + ((n + 1 : ℕ) : ℝ) by linarith).ne'
  obtain ⟨M, hM⟩ := hS.bddAbove_image hq
  refine ⟨M, fun f B hf hB s hs => ?_⟩
  have hB₀ := (norm_nonneg _).trans (hB 0 (Nat.zero_le _) 0 (left_mem_Icc.mpr zero_le_one))
  have hcoeff (j : Fin (n + 1)) : ‖taylorCoefficients (n + 1) f j‖ ≤ B := by
    have hfact : (1 : ℝ) ≤ j.val ! := by exact_mod_cast Nat.factorial_pos j.val
    rw [taylorCoefficients, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      ← div_eq_inv_mul]
    exact (div_le_self (norm_nonneg _) hfact).trans
      (hB j.val j.isLt.le 0 (left_mem_Icc.mpr zero_le_one))
  calc
    _ ≤ ‖denominator (n + 1) s‖ * (B / (s.re + ((n + 1 : ℕ) : ℝ))) +
        ∑ j : Fin (n + 1), ‖∏ i ∈ Finset.univ.erase j, (s + (Fin.val i : ℂ))‖ * B := by
      refine (norm_numerator_le_of_bounds
        (fun t ht => taylor_remainder_bound n hf (hB (n + 1) le_rfl) ht) (hhalf hs)).trans ?_
      exact add_le_add le_rfl (Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hcoeff j) (norm_nonneg _))
    _ = q s * B := by
      dsimp only [q]
      rw [add_mul, Finset.sum_mul]
      congr 1
      ring
    _ ≤ M * B := mul_le_mul_of_nonneg_right (hM (mem_image_of_mem _ hs)) hB₀

end Langlands.TruncatedMellin
