import Langlands.Representation.RealReductive.UnitaryCartan.WeylDerivatives
import Langlands.Representation.RealReductive.UnitaryCayleyVandermonde
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-! # The unitary Vandermonde in exponential coordinates -/

open Filter Function Set Topology
open scoped ContDiff

namespace Langlands.RealReductive

noncomputable section

private theorem contDiff_real_sinc : ContDiff ℝ ∞ Real.sinc := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x = 0
  · subst x
    obtain ⟨R, hR, hsin⟩ := (Real.analyticAt_sin (x := 0)).exists_eq_sum_add_pow_mul 2
    have hsin' (y : ℝ) : Real.sin y = y + y ^ 2 * R y := by
      rw [hsin y]
      simp [Finset.sum_range_succ, iteratedDeriv_one, Real.deriv_sin, smul_eq_mul]
    have he : Real.sinc = fun y => 1 + y * R y := by
      funext y
      by_cases hy : y = 0
      · simp [hy]
      rw [Real.sinc_of_ne_zero hy, hsin']
      field_simp
    rw [he]
    exact contDiffAt_const.add (contDiffAt_id.mul hR.contDiffAt)
  · refine (Real.contDiff_sin.contDiffAt.div contDiffAt_id hx).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact Real.sinc_of_ne_zero hy

private theorem circlePoint_sub_eq_sinc (a b : ℝ) :
    circlePoint a - circlePoint b =
      (circlePoint ((a + b) / 2) * (Real.sinc ((a - b) / 2) : ℂ)) *
        (((a - b : ℝ) : ℂ) * Complex.I) := by
  let s := (a + b) / 2
  let d := (a - b) / 2
  have ha : a = s + d := by simp [s, d]; ring
  have hb : b = s + -d := by simp [s, d]; ring
  have hd : ((a - b : ℝ) : ℂ) = 2 * (d : ℂ) := by
    push_cast
    simp [d]
    ring
  have hm : Real.sinc d * d = Real.sin d := by
    by_cases h : d = 0
    · simp [h]
    · rw [Real.sinc_of_ne_zero h, div_mul_cancel₀ _ h]
  have hmC : (Real.sinc d : ℂ) * (d : ℂ) = (Real.sin d : ℂ) := by exact_mod_cast hm
  calc
    circlePoint a - circlePoint b = circlePoint (s + d) - circlePoint (s + -d) := by
      rw [← ha, ← hb]
    _ = circlePoint s * (circlePoint d - circlePoint (-d)) := by
      rw [circlePoint_add, circlePoint_add, mul_sub]
    _ = circlePoint s * (2 * (Real.sin d : ℂ) * Complex.I) := by
      congr 1
      simp only [circlePoint, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg,
        Complex.sin_neg, ← Complex.ofReal_sin]
      ring
    _ = _ := by
      change circlePoint s * (2 * (Real.sin d : ℂ) * Complex.I) =
        (circlePoint s * (Real.sinc d : ℂ)) * (((a - b : ℝ) : ℂ) * Complex.I)
      rw [← hmC, hd]
      ring

variable {ι : Type*} [Fintype ι] {n : ℕ}

local notation "Angles" => TorusAngles ι n

/-- The multiplier of the linear Vandermonde in exponential coordinates.
The sinc factors give its values at coincident coordinates. -/
def unitaryExponentialVandermondeFactor (θ : Angles) : ℂ :=
  ∏ i : ι, ∏ k : Fin n, ∏ l : Fin n, if k < l then
    circlePoint ((θ (i, k) + θ (i, l)) / 2) *
      (Real.sinc ((θ (i, k) - θ (i, l)) / 2) : ℂ) else 1

theorem contDiff_unitaryExponentialVandermondeFactor :
    ContDiff ℝ ∞ (unitaryExponentialVandermondeFactor (ι := ι) (n := n)) := by
  unfold unitaryExponentialVandermondeFactor
  refine contDiff_prod fun i _ => contDiff_prod fun k _ => contDiff_prod fun l _ => ?_
  by_cases h : k < l
  · simp only [h, ite_true]
    have hk : ContDiff ℝ ∞ (fun θ : Angles => θ (i, k)) := contDiff_apply ℝ _ _
    have hl : ContDiff ℝ ∞ (fun θ : Angles => θ (i, l)) := contDiff_apply ℝ _ _
    exact (contDiff_circlePoint.comp ((hk.add hl).div_const _)).mul
      ((Complex.ofRealCLM.contDiff.comp contDiff_real_sinc).comp ((hk.sub hl).div_const _))
  · simp only [h, ite_false]
    exact contDiff_const

@[simp] theorem unitaryExponentialVandermondeFactor_zero :
    unitaryExponentialVandermondeFactor (0 : Angles) = 1 := by
  simp [unitaryExponentialVandermondeFactor, circlePoint_zero]

theorem vandermonde_eq_unitaryExponentialVandermonde (θ : Angles) :
    vandermonde ι n θ = unitaryExponentialVandermondeFactor θ * unitaryLieVandermonde θ := by
  unfold vandermonde unitaryExponentialVandermondeFactor unitaryLieVandermonde
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  by_cases h : k < l
  · simp only [h, ite_true]
    exact circlePoint_sub_eq_sinc _ _
  · simp [h]

theorem unitaryLieVandermonde_permuteUnitaryAngles (w : UnitaryWeylGroup ι n) (θ : Angles) :
    unitaryLieVandermonde (permuteUnitaryAngles w θ) = unitaryWeylSign w * unitaryLieVandermonde θ := by
  classical
  have hprod (g : Fin n → Fin n → ℂ) (k : Fin n) :
      (∏ l, if k < l then g k l else 1) = ∏ l ∈ Finset.Ioi k, g k l := by
    rw [← Finset.prod_filter]
    congr 1
    ext l
    simp
  simp only [unitaryLieVandermonde, unitaryWeylSign, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  let g (k l : Fin n) := (((θ (i, k) - θ (i, l) : ℝ) : ℂ) * Complex.I)
  change (∏ k, ∏ l, if k < l then g (w i k) (w i l) else 1) =
    ((w i).sign : ℂ) * ∏ k, ∏ l, if k < l then g k l else 1
  simp_rw [hprod (fun k l => g (w i k) (w i l)), hprod g]
  refine (w i).prod_Ioi_comp_eq_sign_mul_prod fun k l => ?_
  simp only [g, Complex.ofReal_sub]
  ring

theorem unitaryExponentialVandermondeFactor_permuteUnitaryAngles
    (w : UnitaryWeylGroup ι n) (θ : Angles) :
    unitaryExponentialVandermondeFactor (permuteUnitaryAngles w θ) =
      unitaryExponentialVandermondeFactor θ := by
  classical
  have hc := contDiff_unitaryExponentialVandermondeFactor (ι := ι) (n := n)
  have he : (fun z => unitaryExponentialVandermondeFactor (permuteUnitaryAngles w z)) =
      unitaryExponentialVandermondeFactor :=
    Continuous.ext_on dense_unitaryRegularAngles
      (hc.continuous.comp (permuteUnitaryAnglesLinear w).continuous) hc.continuous (by
        intro z hz
        have hL : unitaryLieVandermonde z ≠ 0 := by
          intro h
          exact hz (by rw [vandermonde_eq_unitaryExponentialVandermonde, h, mul_zero])
        have hV := vandermonde_permuteUnitaryAngles w z
        rw [vandermonde_eq_unitaryExponentialVandermonde (permuteUnitaryAngles w z),
          vandermonde_eq_unitaryExponentialVandermonde z, unitaryLieVandermonde_permuteUnitaryAngles]
          at hV
        exact mul_right_cancel₀ (mul_ne_zero (unitaryWeylSign_ne_zero w) hL)
          (by simpa only [mul_left_comm, mul_assoc] using hV))
  exact congrFun he θ

end

end Langlands.RealReductive
