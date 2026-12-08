import Langlands.Analysis.Meromorphic.SmoothTruncatedMellin

/-! # Truncated Mellin numerators for amplitudes smooth near zero -/

open MeasureTheory Set
open scoped Nat

noncomputable section

namespace Langlands.TruncatedMellin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Taylor coefficients at zero computed on the first half of the integration interval. -/
def endpointCoefficients (N : ℕ) (f : ℝ → E) (j : Fin N) : E :=
  ((j.val ! : ℝ)⁻¹) • iteratedDerivWithin j.val f (Icc 0 (1 / 2)) 0

/-- The truncated Mellin numerator obtained from the Taylor expansion near zero. -/
def endpointNumerator (n : ℕ) (f : ℝ → E) : ℂ → E :=
  numerator f (endpointCoefficients (n + 1) f)

private theorem locallyIntegrableOn_endpointRemainder (n : ℕ) {f : ℝ → E}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    LocallyIntegrableOn (remainder f (endpointCoefficients (n + 1) f)) (Ioi 0) := by
  have hpoly : Continuous fun t : ℝ =>
      ∑ j : Fin (n + 1), (t : ℂ) ^ j.val • endpointCoefficients (n + 1) f j := by fun_prop
  exact ((integrable_indicator_iff measurableSet_Ioc).2
    (((hf.sub hpoly.continuousOn).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
    ).integrableOn.locallyIntegrableOn

private theorem endpointCoefficients_bound (n : ℕ) {f : ℝ → E} {B : ℝ}
    (hB : ∀ j ≤ n + 1, ∀ t ∈ Icc (0 : ℝ) (1 / 2),
      ‖iteratedDerivWithin j f (Icc 0 (1 / 2)) t‖ ≤ B) (j : Fin (n + 1)) :
    ‖endpointCoefficients (n + 1) f j‖ ≤ B := by
  have hfact : (1 : ℝ) ≤ j.val ! := by exact_mod_cast Nat.factorial_pos j.val
  rw [endpointCoefficients, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    ← div_eq_inv_mul]
  exact (div_le_self (norm_nonneg _) hfact).trans
    (hB j.val j.isLt.le 0 (left_mem_Icc.mpr (by norm_num)))

private def endpointRemainderFactor (n : ℕ) : ℝ :=
  ((n : ℝ) + 2) * 2 ^ (n + 1)

/-- A derivative bound near zero and an amplitude bound on `[0,1]`
give a common power estimate for the Taylor remainder. -/
private theorem endpointRemainder_bound (n : ℕ) {f : ℝ → E} {B : ℝ}
    (hf : ContDiffOn ℝ (n + 1) f (Icc (0 : ℝ) (1 / 2)))
    (h₀ : ∀ t ∈ Icc (0 : ℝ) 1, ‖f t‖ ≤ B)
    (hB : ∀ j ≤ n + 1, ∀ t ∈ Icc (0 : ℝ) (1 / 2),
      ‖iteratedDerivWithin j f (Icc 0 (1 / 2)) t‖ ≤ B)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    ‖remainder f (endpointCoefficients (n + 1) f) t‖ ≤
      (endpointRemainderFactor n * B) * t ^ (n + 1) := by
  have hB₀ := (norm_nonneg _).trans (h₀ 0 (left_mem_Icc.mpr zero_le_one))
  rw [remainder, indicator_of_mem ht]
  by_cases ht' : t ≤ 1 / 2
  · have he :
        (∑ j : Fin (n + 1), (t : ℂ) ^ j.val • endpointCoefficients (n + 1) f j) =
          taylorWithinEval f n (Icc 0 (1 / 2)) 0 t := by
      rw [taylor_within_apply, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [endpointCoefficients, ← Complex.ofReal_pow, Complex.coe_smul, smul_smul, sub_zero, mul_comm]
    have hfact : (1 : ℝ) ≤ n ! := by exact_mod_cast Nat.factorial_pos n
    have hC : 1 ≤ endpointRemainderFactor n := by
      unfold endpointRemainderFactor
      exact one_le_mul_of_one_le_of_one_le
        (by linarith [Nat.cast_nonneg (α := ℝ) n]) (one_le_pow₀ (by norm_num))
    have hpow : 0 ≤ t ^ (n + 1) := pow_nonneg ht.1.le _
    rw [he]
    calc
      _ ≤ B * t ^ (n + 1) / n ! := by
        simpa only [sub_zero] using
          taylor_mean_remainder_bound (by norm_num : (0 : ℝ) ≤ 1 / 2) hf ⟨ht.1.le, ht'⟩
            (hB (n + 1) le_rfl)
      _ ≤ B * t ^ (n + 1) := div_le_self (mul_nonneg hB₀ hpow) hfact
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left hB₀ hC) hpow
  · have hterm (j : Fin (n + 1)) :
        ‖(t : ℂ) ^ j.val • endpointCoefficients (n + 1) f j‖ ≤ B := by
      rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ht.1.le ht.2) |>.trans
        (endpointCoefficients_bound n hB j)
    have hp : 1 ≤ (2 : ℝ) ^ (n + 1) * t ^ (n + 1) := by
      rw [← mul_pow]
      exact one_le_pow₀ (by linarith)
    calc
      _ ≤ B + ∑ _j : Fin (n + 1), B :=
        (norm_sub_le _ _).trans (add_le_add (h₀ t (Ioc_subset_Icc_self ht))
          ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hterm j)))
      _ = ((n : ℝ) + 2) * B := by simp; ring
      _ ≤ (((n : ℝ) + 2) * B) * ((2 : ℝ) ^ (n + 1) * t ^ (n + 1)) :=
        le_mul_of_one_le_right (by positivity) hp
      _ = _ := by unfold endpointRemainderFactor; ring

private theorem exists_endpoint_bound (n : ℕ) {f : ℝ → E}
    (hf : ContDiffOn ℝ (n + 1) f (Icc (0 : ℝ) (1 / 2)))
    (hcont : ContinuousOn f (Icc (0 : ℝ) 1)) :
    ∃ B : ℝ, (∀ t ∈ Icc (0 : ℝ) 1, ‖f t‖ ≤ B) ∧
      ∀ j ≤ n + 1, ∀ t ∈ Icc (0 : ℝ) (1 / 2),
        ‖iteratedDerivWithin j f (Icc 0 (1 / 2)) t‖ ≤ B := by
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hderiv (j : Fin (n + 2)) :
      ∃ C : ℝ, ∀ t ∈ Icc (0 : ℝ) (1 / 2),
        ‖iteratedDerivWithin j.val f (Icc 0 (1 / 2)) t‖ ≤ C := by
    have hj : j.val ≤ n + 1 := Nat.lt_succ_iff.mp j.isLt
    exact isCompact_Icc.exists_bound_of_continuousOn
      (hf.continuousOn_iteratedDerivWithin (by exact_mod_cast hj) (uniqueDiffOn_Icc (by norm_num)))
  choose C hC using hderiv
  let D (j : Fin (n + 2)) := max (C j) 0
  refine ⟨max C₀ (∑ j, D j), fun t ht => (hC₀ t ht).trans (le_max_left _ _), ?_⟩
  intro j hj t ht
  let i : Fin (n + 2) := ⟨j, by omega⟩
  calc
    _ ≤ C i := hC i t ht
    _ ≤ D i := le_max_left _ _
    _ ≤ ∑ j, D j := Finset.single_le_sum (fun k _ => le_max_right (C k) 0) (Finset.mem_univ i)
    _ ≤ _ := le_max_right _ _

/-- Smoothness near zero suffices for holomorphy on `Re(s) > -n-1`. -/
theorem differentiableOn_endpointNumerator (n : ℕ) {f : ℝ → E}
    (hf : ContDiffOn ℝ (n + 1) f (Icc (0 : ℝ) (1 / 2)))
    (hcont : ContinuousOn f (Icc (0 : ℝ) 1)) :
    DifferentiableOn ℂ (endpointNumerator n f) {s | -((n + 1 : ℕ) : ℝ) < s.re} := by
  obtain ⟨_, h₀, hB⟩ := exists_endpoint_bound n hf hcont
  exact differentiableOn_numerator (locallyIntegrableOn_endpointRemainder n hcont)
    (fun _ ht => endpointRemainder_bound n hf h₀ hB ht)

/-- For a Banach-valued amplitude the numerator agrees with the cleared integral
on the initial half-plane. -/
theorem endpointNumerator_eq_smul_mellin [CompleteSpace E] (n : ℕ) {f : ℝ → E}
    (hf : ContDiffOn ℝ (n + 1) f (Icc (0 : ℝ) (1 / 2)))
    (hcont : ContinuousOn f (Icc (0 : ℝ) 1)) {s : ℂ} (hs : 0 < s.re) :
    endpointNumerator n f s = denominator (n + 1) s • mellin ((Ioc 0 1).indicator f) s := by
  obtain ⟨_, h₀, hB⟩ := exists_endpoint_bound n hf hcont
  exact numerator_eq_smul_mellin (locallyIntegrableOn_endpointRemainder n hcont)
    (fun _ ht => endpointRemainder_bound n hf h₀ hB ht) hs

/-- Compact-parameter bound in terms of the amplitude on `[0,1]`
and its derivatives on `[0,1/2]`. -/
theorem norm_endpointNumerator_le_on_compact (n : ℕ) {S : Set ℂ} (hS : IsCompact S)
    (hhalf : S ⊆ {s | -((n + 1 : ℕ) : ℝ) < s.re}) :
    ∃ M : ℝ, ∀ (f : ℝ → E) (B : ℝ),
      ContDiffOn ℝ (n + 1) f (Icc (0 : ℝ) (1 / 2)) →
      (∀ t ∈ Icc (0 : ℝ) 1, ‖f t‖ ≤ B) →
      (∀ j ≤ n + 1, ∀ t ∈ Icc (0 : ℝ) (1 / 2),
        ‖iteratedDerivWithin j f (Icc 0 (1 / 2)) t‖ ≤ B) →
      ∀ s ∈ S, ‖endpointNumerator n f s‖ ≤ M * B := by
  let q (s : ℂ) : ℝ := ‖denominator (n + 1) s‖ * endpointRemainderFactor n /
    (s.re + ((n + 1 : ℕ) : ℝ)) +
    ∑ j : Fin (n + 1), ‖∏ i ∈ Finset.univ.erase j, (s + (i.val : ℂ))‖
  have hq : ContinuousOn q S := by
    have hden : Continuous (denominator (n + 1)) := by unfold denominator; fun_prop
    have hsum : Continuous (fun s : ℂ =>
        ∑ j : Fin (n + 1), ‖∏ i ∈ Finset.univ.erase j, (s + (i.val : ℂ))‖) := by fun_prop
    refine ((hden.norm.mul_const _).continuousOn.div (by fun_prop) fun s hs => ?_).add
      hsum.continuousOn
    have hs' : -((n + 1 : ℕ) : ℝ) < s.re := hhalf hs
    exact (show 0 < s.re + ((n + 1 : ℕ) : ℝ) by linarith).ne'
  obtain ⟨M, hM⟩ := hS.bddAbove_image hq
  refine ⟨M, fun f B hf h₀ hB s hs => ?_⟩
  have hB₀ := (norm_nonneg _).trans (h₀ 0 (left_mem_Icc.mpr zero_le_one))
  calc
    ‖endpointNumerator n f s‖ ≤ ‖denominator (n + 1) s‖ *
        (endpointRemainderFactor n * B / (s.re + ((n + 1 : ℕ) : ℝ))) +
          ∑ j : Fin (n + 1), ‖∏ i ∈ Finset.univ.erase j, (s + (i.val : ℂ))‖ * B := by
      refine (norm_numerator_le_of_bounds
        (fun _ ht => endpointRemainder_bound n hf h₀ hB ht) (hhalf hs)).trans ?_
      exact add_le_add le_rfl (Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (endpointCoefficients_bound n hB j) (norm_nonneg _))
    _ = q s * B := by
      dsimp only [q]
      rw [add_mul, Finset.sum_mul]
      congr 1
      ring
    _ ≤ M * B := mul_le_mul_of_nonneg_right (hM (mem_image_of_mem _ hs)) hB₀

end Langlands.TruncatedMellin
