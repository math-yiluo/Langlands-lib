import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallRealOrbit

/-! # The central Fourier integral of a multipliable root -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Heisenberg

open Langlands.LocalFactor.Archimedean.RealSwapGamma
open Langlands.Archimedean.RealBlockFourierFinite Langlands.Archimedean.RealBlockMultiplier
open Langlands.Archimedean.RealSwapLandingRankOne
open Langlands.NormalizedIntertwining.Archimedean.RealRankOneFourier
open RealKernel
open private factor factor_mul meromorphic_lowest from
  Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallRealKernel
open private generic continuous_gamma from
  Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallRealOrbit
open private integrableOn_mode from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealRankOneParity
open _root_.MeasureTheory Set
open scoped Real

/-- Fourier coefficient in the angle measured from the positive real axis. -/
def centered (m : ℤ) (s : ℂ) : ℂ := expMode m (-(π / 2)) * modeIntegral m s

private theorem mode_sum (m n : ℤ) (θ : ℝ) :
    expMode (m + n) θ = expMode m θ * expMode n θ :=
  congrFun (expMode_add m n).symm θ

private theorem first (θ : ℝ) : expMode 1 θ = Real.cos θ + Real.sin θ * Complex.I := by
  rw [expMode, Int.cast_one, one_mul, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

private theorem phase : expMode 1 (-(π / 2)) = -Complex.I := by
  simp [first]

private theorem phase_two : expMode 2 (-(π / 2)) = -1 := by
  rw [show (2 : ℤ) = 1 + 1 by decide, mode_sum, phase, neg_mul_neg, Complex.I_mul_I]

private theorem sine (m : ℤ) (s : ℂ) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    2 * expMode (m+1) (-(π/2)) * modeIntegrand (m+1) (s+1) θ =
    expMode m (-(π/2)) * modeIntegrand m s θ +
    expMode (m+2) (-(π/2)) * modeIntegrand (m+2) s θ := by
  have hs := Complex.ofReal_ne_zero.mpr (sin_pos_of_mem_Ioo hθ).ne'
  have he : expMode 1 θ * (2 * (Real.sin θ : ℂ) * Complex.I) = expMode 2 θ - 1 := by
    have h : (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq θ
    rw [show (2 : ℤ) = 1+1 by decide, mode_sum, first]
    linear_combination -h + (Real.sin θ : ℂ) ^ 2 * Complex.I_sq
  rw [modeIntegrand, modeIntegrand, modeIntegrand, add_sub_cancel_right,
    show (Real.sin θ : ℂ) ^ s = (Real.sin θ : ℂ) ^ (s-1) * Real.sin θ by
      simpa using (Complex.cpow_add (s-1) 1 hs)]
  simp only [mode_sum m, phase, phase_two]
  linear_combination -expMode m (-(π/2)) * (Real.sin θ : ℂ) ^ (s-1) * expMode m θ * he

private theorem centered_add (m : ℤ) {s : ℂ} (hs : 0 < s.re) :
    2 * centered (m+1) (s+1) = centered m s + centered (m+2) s := by
  unfold centered modeIntegral
  rw [← mul_assoc, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrableOn_mode hs m).const_mul _) ((integrableOn_mode hs (m+2)).const_mul _)]
  exact setIntegral_congr_fun measurableSet_Ioo fun θ hθ => sine m s hθ

private theorem centered_rec (m : ℤ) {s : ℂ} (hs : 0 < s.re) :
    (s + 1 + m) * centered (m+2) s = (s - 1 - m) * centered m s := by
  rw [centered, centered, mode_sum, phase_two]
  linear_combination -expMode m (-(π/2)) * modeIntegral_recurrence hs m

theorem up (m : ℤ) {s : ℂ} (hs : 0 < s.re) :
    (s + 1 + m) * centered (m+1) (s+1) = s * centered m s := by
  linear_combination (s + 1 + m) / 2 * centered_add m hs + centered_rec m hs / 2

theorem down (m : ℤ) {s : ℂ} (hs : 0 < s.re) :
    (s + 1 - m) * centered (m-1) (s+1) = s * centered m s := by
  have ha := centered_add (m-2) hs
  have hr := centered_rec (m-2) hs
  rw [show m-2+1 = m-1 by omega, sub_add_cancel] at ha
  rw [sub_add_cancel, Int.cast_sub, Int.cast_ofNat] at hr
  linear_combination (s + 1 - m) / 2 * ha - hr / 2

/-- Scalar on constants with the short root parameter `s / 2` and long root parameter `s`. -/
def constantMode (m : ℤ) (e : Fin 2) (s : ℂ) : ℂ :=
  4 * π / (s - m) * factor e s (m + 1)

theorem constantMode_eq {m : ℤ} {e : Fin 2} (he : Even (m + 1 - (e.val : ℤ)))
    {s : ℂ} (hs : 0 < s.re) (hn : s.im ≠ 0) :
    constantMode m e s = 4 * π / s * centered m (s+1) := by
  have h := down (m+1) hs
  rw [add_sub_cancel_right, Int.cast_add, Int.cast_one] at h
  have hs' : s ≠ 0 := ne_of_apply_ne Complex.re hs.ne'
  have hm : s - m ≠ 0 := fun h => hn (by rw [sub_eq_zero.mp h]; simp)
  have hf : factor e s (m+1) = centered (m+1) s := by
    rw [centered, modeIntegral_eq_gammaReal_mul_genericMultiplier hs e.isLt he,
      factor, lowest, realStep, inv_div, mul_comm (expMode _ _)]
  rw [constantMode, hf]
  field_simp
  linear_combination -h

private theorem phase_parity {k : ℤ} {e : Fin 2} (he : Even (k - (e.val : ℤ))) :
    expMode k (-π) = (-1 : ℂ) ^ e.val := by
  obtain ⟨l, hl⟩ := he
  have h : k = e.val + 2 * l := by omega
  rw [expMode, mul_assoc, Complex.exp_int_mul, Complex.ofReal_neg, neg_mul,
    Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one, h,
    zpow_add₀ (by norm_num), zpow_mul, zpow_natCast]
  simp

theorem constantMode_opposite {m : ℤ} {e : Fin 2} (he : Even (m + 1 - (e.val : ℤ)))
    {s : ℂ} (hs : s.im ≠ 0) :
    constantMode m e (-s) * constantMode m e s =
      (inducedPair m.natAbs (s / 2) * realPair e s)⁻¹ := by
  have ha : ((m.natAbs : ℂ)) ^ 2 = (m : ℂ) ^ 2 := by
    rw [← Int.cast_natCast, Int.natCast_natAbs]
    rcases le_total 0 m with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, Int.cast_neg, neg_sq]
  have h : inducedPair m.natAbs (s/2) = ((-s - m) * (s - m)) / ((4 * π) * (4 * π)) := by
    rw [inducedPair, div_mul_div_comm]
    have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp
    linear_combination 16 * ha
  rw [constantMode, constantMode, mul_mul_mul_comm, factor_mul (generic hs e), phase_parity he,
    mul_assoc (realPair e s)⁻¹, ← mul_pow, neg_mul_neg, one_mul, one_pow, mul_one,
    h, mul_inv, inv_div, div_mul_div_comm]

theorem meromorphic_constantMode (m : ℤ) (e : Fin 2) {s : ℂ} {g : ℂ → ℂ}
    (hg : AnalyticAt ℂ g s) : MeromorphicAt (fun z => constantMode m e (g z)) s := by
  unfold constantMode factor
  refine ((MeromorphicAt.const _ _).div (hg.sub analyticAt_const).meromorphicAt).mul
    (((meromorphic_lowest e hg).mul ?_).mul (MeromorphicAt.const _ _))
  have h (n : ℕ) : MeromorphicAt (fun z => genericSeq (g z) e.val n) s := by
    unfold genericSeq
    refine MeromorphicAt.fun_prod fun i _ => ?_
    exact (analyticAt_const.sub hg).meromorphicAt.div (analyticAt_const.add hg).meromorphicAt
  unfold genericMultiplier Langlands.Archimedean.RealBlockMultiplier.extend
  split_ifs
  · exact h _
  · exact (MeromorphicAt.const _ _).mul (h _)

theorem continuous_constantMode (m : ℤ) (e : Fin 2) {s : ℂ} (hs : s.im ≠ 0) :
    ContinuousAt (constantMode m e) s := by
  have h₁ : (s + (e.val : ℂ)).im ≠ 0 := by simpa using hs
  have h₂ : (s + (e.val : ℂ) + 1).im ≠ 0 := by simpa using hs
  have hn : Complex.Gammaℝ (s + (e.val : ℂ) + 1) ≠ 0 := by
    intro he
    obtain ⟨n, he⟩ := Complex.Gammaℝ_eq_zero_iff.mp he
    exact h₂ (by rw [he]; simp)
  have hm : s - m ≠ 0 := fun h => hs (by rw [sub_eq_zero.mp h]; simp)
  have h₃ : ContinuousAt (fun u => Complex.Gammaℝ (u + (e.val : ℂ))) s :=
    (continuous_gamma h₁).comp (f := fun u => u + (e.val : ℂ)) (x := s) (by fun_prop)
  have h₄ : ContinuousAt (fun u => Complex.Gammaℝ (u + (e.val : ℂ) + 1)) s :=
    (continuous_gamma h₂).comp (f := fun u => u + (e.val : ℂ) + 1) (x := s) (by fun_prop)
  unfold constantMode factor lowest realStep
  simp only [inv_div]
  refine (continuousAt_const.div (continuousAt_id.sub continuousAt_const) hm).mul
    (((continuousAt_const.mul (h₃.div h₄ hn)).mul ?_).mul continuousAt_const)
  have hh (n : ℕ) : ContinuousAt (fun u => genericSeq u e.val n) s :=
    (analyticAt_genericSeq _ _ fun j _ => genericSeq_denom_ne_zero_of_ne (generic hs e).2 j).continuousAt
  unfold genericMultiplier Langlands.Archimedean.RealBlockMultiplier.extend
  split_ifs
  · exact hh _
  · exact continuousAt_const.mul (hh _)

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Heisenberg
