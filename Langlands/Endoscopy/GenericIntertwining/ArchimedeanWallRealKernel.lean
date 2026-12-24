import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallDensity
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealRankOneParity
import Langlands.Representation.Archimedean.RealBlockMultiplierNormalization

/-! # Opposite unnormalized real root integrals on compact rotation orbits -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.RealKernel

open Langlands.LocalFactor.Archimedean.RealSwapGamma
open Langlands.Archimedean.RealBlockFourierFinite Langlands.Archimedean.RealBlockMultiplier
open Langlands.Archimedean.RealSwapLandingRankOne
open Langlands.NormalizedIntertwining.Archimedean.RealRankOneFourier
open _root_.MeasureTheory Set
open scoped Real

variable {N : ℕ} {p : Fin 2} {F : ℝ → ℂ} {u : ℂ}

/-- Lowest sine mode, before the rotation of the compact coordinate. -/
def lowest (p : Fin 2) (u : ℂ) : ℂ :=
  Complex.I ^ p.val * (realStep (u + (p.val : ℂ)))⁻¹

/-- The integral on an orbit of degree at most `N`, centered at angle zero. -/
def value (p : Fin 2) (N : ℕ) (u : ℂ) (F : ℝ → ℂ) (t : ℝ) : ℂ :=
  lowest p u * rotationFourierMultiplier p.val N F u (t - π / 2)

theorem integral_eq (hF : F ∈ trigPoly N) (hp : ∀ t, F (t + π) = (-1 : ℂ) ^ p.val * F t)
    (hu : 0 < u.re) (t : ℝ) (f : ℝ → ℂ)
    (hf : ∀ θ ∈ Ioo 0 π, f (cotan θ) = (Real.sin θ : ℂ) ^ (u + 1) * F (θ + (t - π / 2))) :
    (∫ x, f x) = value p N u F t := by
  have he := (angleIntegral_translate_eq_fourierMultiplier hF p.isLt hp hu (t - π / 2)).2
  rw [value, lowest, realStep, inv_div, ← he, integral_eq_integral_cotan]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
  have hs : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sin_pos_of_mem_Ioo hθ).ne'
  rw [hf θ hθ, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow, ← mul_assoc,
    ← Complex.cpow_natCast, ← Complex.cpow_neg, ← Complex.cpow_add _ _ hs]
  push_cast
  ring_nf

private theorem meromorphic_lowest (p : Fin 2) {g : ℂ → ℂ} {z : ℂ} (hg : AnalyticAt ℂ g z) :
    MeromorphicAt (fun w => lowest p (g w)) z := by
  have h₁ : AnalyticAt ℂ (fun w => (Complex.Gammaℝ (g w + (p.val : ℂ)))⁻¹) z :=
    (Complex.differentiable_Gammaℝ_inv.analyticAt _).comp (hg.add analyticAt_const)
  have h₂ : AnalyticAt ℂ (fun w => (Complex.Gammaℝ (g w + (p.val : ℂ) + 1))⁻¹) z :=
    (Complex.differentiable_Gammaℝ_inv.analyticAt _).comp ((hg.add analyticAt_const).add analyticAt_const)
  unfold lowest realStep
  refine (MeromorphicAt.const _ _).fun_mul ?_
  exact (h₂.meromorphicAt.fun_div h₁.meromorphicAt).congr
    (Filter.Eventually.of_forall fun w => by simp only [div_eq_mul_inv, mul_inv, inv_inv])

theorem meromorphic_value (p : Fin 2) (N : ℕ) (F : ℝ → ℂ) (t : ℝ)
    {g : ℂ → ℂ} {z : ℂ} (hg : AnalyticAt ℂ g z) :
    MeromorphicAt (fun w => value p N (g w) F t) z := by
  unfold value rotationFourierMultiplier
  refine (meromorphic_lowest p hg).fun_mul ((MeromorphicAt.const _ _).fun_mul ?_)
  refine MeromorphicAt.fun_sum fun k _ => ?_
  refine ((MeromorphicAt.const _ _).fun_mul ?_).fun_mul (MeromorphicAt.const _ _)
  have h (m : ℕ) : MeromorphicAt (fun w => genericSeq (g w) p.val m) z := by
    unfold genericSeq
    refine MeromorphicAt.fun_prod fun i _ => ?_
    exact (analyticAt_const.sub hg).meromorphicAt.div (analyticAt_const.add hg).meromorphicAt
  unfold genericMultiplier Langlands.Archimedean.RealBlockMultiplier.extend
  split_ifs
  · exact h _
  · exact (MeromorphicAt.const _ _).mul (h _)

private def factor (p : Fin 2) (u : ℂ) (k : ℤ) : ℂ :=
  lowest p u * genericMultiplier u p.val k * expMode k (-(π / 2))

private theorem mode_add (k : ℤ) (s t : ℝ) : expMode k (s + t) = expMode k s * expMode k t := by
  simp only [expMode, Complex.ofReal_add, mul_add, add_mul, Complex.exp_add]

private theorem expansion (p : Fin 2) (N : ℕ) (u : ℂ) (F : ℝ → ℂ) :
    value p N u F = (2 * (π : ℂ))⁻¹ •
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N, (factor p u k * coeff k F) • expMode k := by
  funext t
  simp only [value, rotationFourierMultiplier, sub_eq_add_neg, mode_add, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul]
  rw [mul_left_comm, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by unfold factor; ring

theorem value_mem (p : Fin 2) (N : ℕ) (u : ℂ) (F : ℝ → ℂ) : value p N u F ∈ trigPoly N := by
  rw [expansion]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k hk => ?_)
  exact Submodule.smul_mem _ _ (expMode_mem_trigPoly (abs_le.mpr (Finset.mem_Icc.mp hk)))

private theorem coeff_sum_modes (j : ℤ) (S : Finset ℤ) (a : ℤ → ℂ) :
    coeff j (∑ k ∈ S, a k • expMode k) = ∑ k ∈ S, a k * coeff j (expMode k) := by
  simp only [← coeff_smul]
  simp only [coeff, Finset.sum_apply, Finset.sum_mul]
  exact intervalIntegral.integral_finsetSum fun k _ =>
    intervalIntegrable_coeff ((continuous_expMode k).const_smul (a k)) j _ _

private theorem coeff_value (hF : F ∈ trigPoly N) (p : Fin 2) (u : ℂ) (k : ℤ) :
    coeff k (value p N u F) = factor p u k * coeff k F := by
  rw [expansion, coeff_smul, coeff_sum_modes]
  simp_rw [coeff_expMode, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq']
  split_ifs with hk
  · have hπ : 2 * (π : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    rw [mul_comm (_ * _), ← mul_assoc, inv_mul_cancel₀ hπ, one_mul]
  · have hN : (N : ℤ) < |k| := lt_of_not_ge fun h => hk (Finset.mem_Icc.mpr (abs_le.mp h))
    simp only [coeff_eq_zero_of_mem_trigPoly hF hN, mul_zero]

private theorem factor_mul (hu : IsGenericParameter u p.val) (k : ℤ) :
    factor p (-u) k * factor p u k =
      (realPair p u)⁻¹ * (-1 : ℂ) ^ p.val * expMode k (-π) := by
  have hI : Complex.I ^ p.val * Complex.I ^ p.val = (-1 : ℂ) ^ p.val := by
    rw [← mul_pow, Complex.I_mul_I]
  have he : expMode k (-(π / 2)) * expMode k (-(π / 2)) = expMode k (-π) := by
    rw [← mode_add, show -(π / 2) + -(π / 2) = -π by ring]
  have hm := genericMultiplier_mul_neg hu k
  rw [← he, ← hI, realPair, mul_inv]
  unfold factor lowest
  symm
  refine (mul_one _).symm.trans ?_
  rw [← hm]
  ring

theorem opposite (hF : F ∈ trigPoly N) (hp : ∀ t, F (t + π) = (-1 : ℂ) ^ p.val * F t)
    (hu : IsGenericParameter u p.val) (t : ℝ) :
    value p N (-u) (value p N u F) t = (realPair p u)⁻¹ * F t := by
  have ht := hp (t + -π)
  rw [show t + -π + π = t by ring] at ht
  rw [eq_sum_coeff_of_mem_trigPoly (value_mem p N (-u) (value p N u F)), ht,
    eq_sum_coeff_of_mem_trigPoly hF (t + -π)]
  simp only [coeff_value (value_mem p N u F), coeff_value hF, ← mul_assoc, factor_mul hu, mode_add]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.RealKernel
