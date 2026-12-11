import Langlands.Analysis.HolomorphicSystemDescent
import Mathlib.Analysis.Asymptotics.Lemmas

/-! # Clearing poles of a descended logarithmic factor -/

noncomputable section

open Asymptotics Set
open scoped BigOperators Topology

set_option autoImplicit false

namespace Langlands.Analysis

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The product of discs of radii `exp (r i)`. -/
def logarithmicPolydisc (r : ι → ℝ) : Set (ι → ℂ) :=
  {z | ∀ i, ‖z i‖ < Real.exp (r i)}

theorem isOpen_logarithmicPolydisc (r : ι → ℝ) : IsOpen (logarithmicPolydisc r) := by
  have heq : logarithmicPolydisc r = ⋂ i, {z : ι → ℂ | ‖z i‖ < Real.exp (r i)} := by
    ext z
    simp [logarithmicPolydisc]
  rw [heq]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply i).norm continuous_const

/-- The monomial having degree `m` in each coordinate. -/
def coordinateMonomial (m : ℕ) (z : ι → ℂ) : ℂ :=
  ∏ i, z i ^ m

theorem differentiable_coordinateMonomial (m : ℕ) :
    Differentiable ℂ (coordinateMonomial m : (ι → ℂ) → ℂ) := by
  classical
  intro z
  have hd (i : ι) : DifferentiableAt ℂ (fun y : ι → ℂ => y i ^ m) z :=
    (ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ).differentiableAt.pow m
  change DifferentiableAt ℂ (fun y : ι → ℂ => ∏ i, y i ^ m) z
  exact (HasFDerivAt.finsetProd (u := Finset.univ) fun i _ => (hd i).hasFDerivAt).differentiableAt

/-- Multiply by the squares of all coordinates and extend by zero on the coordinate divisors. -/
def extendVanishingPolydisc (P : (ι → ℂ) → E) (z : ι → ℂ) : E := by
  classical
  exact if ∀ i, z i ≠ 0 then coordinateMonomial 2 z • P z else 0

theorem extendVanishingPolydisc_of_mem {P : (ι → ℂ) → E} {r : ι → ℝ} {z : ι → ℂ}
    (hz : z ∈ puncturedPolydisc r) :
    extendVanishingPolydisc P z = coordinateMonomial 2 z • P z := by
  classical
  exact ite_eq_left fun i => (hz i).1

private theorem norm_coordinateMonomial_sq_le [DecidableEq ι] {r : ι → ℝ} {a z : ι → ℂ}
    (hz : z ∈ logarithmicPolydisc r) (j : ι) (haj : a j = 0) :
    ‖coordinateMonomial 2 z‖ ≤
      (∏ i ∈ Finset.univ.erase j, Real.exp (r i) ^ 2) * ‖z - a‖ ^ 2 := by
  have hj : ‖z j‖ ≤ ‖z - a‖ := by
    simpa only [Pi.sub_apply, haj, sub_zero] using norm_le_pi_norm (z - a) j
  rw [coordinateMonomial, norm_prod, ← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  simp only [norm_pow]
  exact mul_le_mul
    (Finset.prod_le_prod₀ (fun i _ => sq_nonneg _) (fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (hz i).le _))
    (pow_le_pow_left₀ (norm_nonneg _) hj _) (sq_nonneg _)
    (Finset.prod_nonneg fun i _ => sq_nonneg _)

/-- A bounded holomorphic function on a punctured polydisc extends holomorphically after
multiplication by the squares of the coordinates. -/
theorem differentiableOn_extendVanishingPolydisc {P : (ι → ℂ) → E} {r : ι → ℝ}
    (hP : DifferentiableOn ℂ P (puncturedPolydisc r)) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ z ∈ puncturedPolydisc r, ‖P z‖ ≤ M) :
    DifferentiableOn ℂ (extendVanishingPolydisc P) (logarithmicPolydisc r) := by
  classical
  intro a ha
  by_cases ha' : ∀ i, a i ≠ 0
  · have hpunctured : a ∈ puncturedPolydisc r := fun i => ⟨ha' i, ha i⟩
    have hdiff := (differentiable_coordinateMonomial 2 a).smul
      ((hP a hpunctured).differentiableAt ((isOpen_puncturedPolydisc r).mem_nhds hpunctured))
    refine (hdiff.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [(isOpen_puncturedPolydisc r).mem_nhds hpunctured] with z hz
    exact extendVanishingPolydisc_of_mem hz
  · obtain ⟨j, hj⟩ := not_forall.mp ha'
    have haj : a j = 0 := not_not.mp hj
    let R : ℝ := ∏ i ∈ Finset.univ.erase j, Real.exp (r i) ^ 2
    have hR : 0 ≤ R := Finset.prod_nonneg fun i _ => sq_nonneg _
    have hzero : extendVanishingPolydisc P a = 0 := ite_eq_right ha'
    have hbound' : extendVanishingPolydisc P =O[𝓝 a] (fun z => ‖z - a‖ ^ 2) := by
      refine isBigO_iff.mpr ⟨R * M, ?_⟩
      filter_upwards [(isOpen_logarithmicPolydisc r).mem_nhds ha] with z hz
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      by_cases hz' : ∀ i, z i ≠ 0
      · have hpunctured : z ∈ puncturedPolydisc r := fun i => ⟨hz' i, hz i⟩
        rw [extendVanishingPolydisc_of_mem hpunctured, norm_smul]
        calc
          ‖coordinateMonomial 2 z‖ * ‖P z‖ ≤ (R * ‖z - a‖ ^ 2) * M :=
            mul_le_mul (norm_coordinateMonomial_sq_le hz j haj) (hbound z hpunctured)
              (norm_nonneg _) (mul_nonneg hR (sq_nonneg _))
          _ = R * M * ‖z - a‖ ^ 2 := by ring
      · rw [show extendVanishingPolydisc P z = 0 from ite_eq_right hz', norm_zero]
        exact mul_nonneg (mul_nonneg hR hM) (sq_nonneg _)
    have hd : HasFDerivAt (extendVanishingPolydisc P) (0 : (ι → ℂ) →L[ℂ] E) a := by
      rw [hasFDerivAt_iff_isLittleO]
      simpa only [hzero, zero_apply, sub_zero] using
        hbound'.trans_isLittleO (isLittleO_pow_sub_sub a (m := 2) one_lt_two)
    exact hd.differentiableAt.differentiableWithinAt

/-- Any integer degree at least the logarithmic growth exponent yields a bounded
monomial multiple of the descent on the punctured polydisc. -/
theorem norm_monomial_smul_logarithmicDescent_le {F : (ι → ℂ) → E} {r : ι → ℝ}
    (hr : ∀ i, r i ≤ 0) {C K : ℝ} (hC : 0 ≤ C) {m : ℕ} (hm : K ≤ m)
    (hF : ∀ w ∈ logarithmicDomain r, (∀ i, |(w i).im| ≤ Real.pi) →
      ‖F w‖ ≤ C * Real.exp (K * ∑ i, |(w i).re|)) :
    ∀ z ∈ puncturedPolydisc r,
      ‖coordinateMonomial m z • logarithmicDescent F z‖ ≤ C := by
  intro z hz
  let w : ι → ℂ := fun i => Complex.log (z i)
  let S : ℝ := ∑ i, Real.log ‖z i‖
  have hw : w ∈ logarithmicDomain r := fun i => by
    change (Complex.log (z i)).re < r i
    rw [Complex.log_re]
    exact (Real.log_lt_iff_lt_exp (norm_pos_iff.mpr (hz i).1)).mpr (hz i).2
  have him (i : ι) : |(w i).im| ≤ Real.pi := by
    change |(Complex.log (z i)).im| ≤ Real.pi
    rw [Complex.log_im]
    exact Complex.abs_arg_le_pi (z i)
  have hlog (i : ι) : Real.log ‖z i‖ ≤ 0 := by
    rw [← Complex.log_re]
    exact (hw i).le.trans (hr i)
  have hS : S ≤ 0 := Finset.sum_nonpos fun i _ => hlog i
  have habs : (∑ i, |(w i).re|) = -S := by
    change (∑ i, |(Complex.log (z i)).re|) = -S
    simp only [Complex.log_re, abs_of_nonpos (hlog _), Finset.sum_neg_distrib, S]
  have hmono : ‖coordinateMonomial m z‖ = Real.exp ((m : ℝ) * S) := by
    dsimp only [coordinateMonomial, S]
    rw [norm_prod, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [norm_pow, Real.exp_nat_mul, Real.exp_log (norm_pos_iff.mpr (hz i).1)]
  have hFw := hF w hw him
  rw [habs] at hFw
  rw [norm_smul, hmono]
  calc
    Real.exp ((m : ℝ) * S) * ‖logarithmicDescent F z‖ ≤
        Real.exp ((m : ℝ) * S) * (C * Real.exp (K * (-S))) :=
      mul_le_mul_of_nonneg_left hFw (Real.exp_pos _).le
    _ = C * Real.exp (((m : ℝ) - K) * S) := by
      rw [show ((m : ℝ) - K) * S = (m : ℝ) * S + K * (-S) by ring, Real.exp_add]
      ring
    _ ≤ C := by
      simpa only [Real.exp_zero, mul_one] using mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hm) hS)) hC

/-- Exponential growth in the real logarithmic coordinates gives a bounded function
after multiplication by a monomial on the punctured polydisc. -/
theorem exists_norm_monomial_smul_logarithmicDescent_le {F : (ι → ℂ) → E} {r : ι → ℝ}
    (hr : ∀ i, r i ≤ 0) {C K : ℝ} (hC : 0 ≤ C)
    (hF : ∀ w ∈ logarithmicDomain r, (∀ i, |(w i).im| ≤ Real.pi) →
      ‖F w‖ ≤ C * Real.exp (K * ∑ i, |(w i).re|)) :
    ∃ m : ℕ, ∀ z ∈ puncturedPolydisc r,
      ‖coordinateMonomial m z • logarithmicDescent F z‖ ≤ C := by
  obtain ⟨m, hm⟩ := exists_nat_ge K
  exact ⟨m, norm_monomial_smul_logarithmicDescent_le hr hC hm hF⟩

/-- A periodic holomorphic function of at most exponential growth on a bounded imaginary
strip has a holomorphic monomial multiple after descent. -/
theorem exists_holomorphic_monomial_logarithmicDescent {F : (ι → ℂ) → E} {r : ι → ℝ}
    (hr : ∀ i, r i ≤ 0) {C K : ℝ} (hC : 0 ≤ C)
    (hF : DifferentiableOn ℂ F (logarithmicDomain r))
    (hperiod : ∀ w ∈ logarithmicDomain r, ∀ n : ι → ℤ, F (w + logarithmicPeriod n) = F w)
    (hgrowth : ∀ w ∈ logarithmicDomain r, (∀ i, |(w i).im| ≤ Real.pi) →
      ‖F w‖ ≤ C * Real.exp (K * ∑ i, |(w i).re|)) :
    ∃ (m : ℕ) (Q : (ι → ℂ) → E), DifferentiableOn ℂ Q (logarithmicPolydisc r) ∧
      EqOn Q (fun z => coordinateMonomial m z • logarithmicDescent F z) (puncturedPolydisc r) := by
  obtain ⟨m, hbound⟩ := exists_norm_monomial_smul_logarithmicDescent_le hr hC hgrowth
  let P (z : ι → ℂ) := coordinateMonomial m z • logarithmicDescent F z
  have hP : DifferentiableOn ℂ P (puncturedPolydisc r) :=
    (differentiable_coordinateMonomial m).differentiableOn.smul
      (differentiableOn_logarithmicDescent hF hperiod)
  refine ⟨m + 2, extendVanishingPolydisc P, differentiableOn_extendVanishingPolydisc hP hC hbound,
    fun z hz => ?_⟩
  rw [extendVanishingPolydisc_of_mem hz]
  change coordinateMonomial 2 z • (coordinateMonomial m z • logarithmicDescent F z) =
    coordinateMonomial (m + 2) z • logarithmicDescent F z
  rw [← mul_smul, mul_comm]
  simp only [coordinateMonomial, pow_add, Finset.prod_mul_distrib]

end Langlands.Analysis
