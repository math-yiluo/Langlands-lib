import Langlands.Covering.KazhdanPatterson.KPArchimedeanMellin
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Mellin cancellation for the complex rank-one polar integral -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Metric Set
open LocalFactor.Archimedean

/-- The angular weight of integer order `d`. -/
def polarPhase (d : ℤ) (θ : ℝ) : ℂ :=
  Complex.exp ((d : ℂ) * Complex.I * (θ : ℂ))

private theorem continuous_polarPhase (d : ℤ) : Continuous (polarPhase d) :=
  Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

private theorem norm_polarPhase (d : ℤ) (θ : ℝ) : ‖polarPhase d θ‖ = 1 := by
  simp [polarPhase, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

private theorem polarPhase_mul (d e : ℤ) (θ : ℝ) :
    polarPhase d θ * polarPhase e θ = polarPhase (d + e) θ := by
  simp only [polarPhase, ← Complex.exp_add, Int.cast_add, add_mul]

private theorem star_polarPhase_one (θ : ℝ) :
    star (polarPhase 1 θ) = polarPhase (-1) θ := by
  change starRingEnd ℂ (polarPhase 1 θ) = _
  simp [polarPhase, ← Complex.exp_conj, map_mul]

private theorem integral_polarPhase_eq_zero {d : ℤ} (hd : d ≠ 0) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), polarPhase d θ = 0 := by
  have hc : (d : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hd) Complex.I_ne_zero
  change (∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp ((d : ℂ) * Complex.I * θ)) = 0
  rw [integral_exp_mul_complex hc]
  push_cast
  rw [show (d : ℂ) * Complex.I * (2 * (Real.pi : ℂ)) =
    (d : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by ring]
  simp [Complex.exp_int_mul_two_pi_mul_I]

/-- The weighted angular average of an amplitude on the disk of radius one. -/
def complexAngularAverage (d : ℤ) (F : ℂ → ℂ) (t : ℝ) : ℂ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi), polarPhase d θ * F (t • polarPhase 1 θ)

private theorem polar_mem_closedBall {t : ℝ} (ht : t ∈ Icc 0 1) (θ : ℝ) :
    t • polarPhase 1 θ ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall, dist_zero_right, norm_smul, norm_polarPhase, mul_one, Real.norm_eq_abs,
    abs_of_nonneg ht.1]
  exact ht.2

private theorem continuous_angleIntegrand {F : ℂ → ℂ}
    (hF : ContinuousOn F (closedBall 0 1)) (d : ℤ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    Continuous (fun θ : ℝ => polarPhase d θ * F (t • polarPhase 1 θ)) := by
  apply (continuous_polarPhase d).mul
  rw [← continuousOn_univ]
  exact ContinuousOn.comp' (g := F) (f := fun θ : ℝ => t • polarPhase 1 θ) hF
    ((continuous_polarPhase 1).const_smul t).continuousOn
    (fun θ _ => polar_mem_closedBall ht θ)

private theorem continuousOn_complexAngularAverage {F : ℂ → ℂ}
    (hF : ContinuousOn F (closedBall 0 1)) (d : ℤ) :
    ContinuousOn (complexAngularAverage d F) (Icc 0 1) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hF
  have hb : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  change ContinuousOn (fun t => ∫ θ in (0 : ℝ)..(2 * Real.pi),
    polarPhase d θ * F (t • polarPhase 1 θ)) (Icc 0 1)
  simp only [intervalIntegral.integral_of_le hb]
  refine continuousOn_of_dominated (bound := fun _ => C)
    (fun t ht => (continuous_angleIntegrand hF d ht).aestronglyMeasurable)
    (fun t ht => Eventually.of_forall fun θ => ?_) (integrable_const C)
    (Eventually.of_forall fun θ => ?_)
  · simpa only [norm_mul, norm_polarPhase, one_mul] using hC _ (polar_mem_closedBall ht θ)
  · apply ContinuousOn.mul continuousOn_const
    exact ContinuousOn.comp' (g := F) (f := fun t : ℝ => t • polarPhase 1 θ) hF
      (continuous_id.smul continuous_const).continuousOn
      (fun _ ht => polar_mem_closedBall ht θ)

private theorem exists_quadratic_remainder {F : ℂ → ℂ}
    (hF : ContinuousOn F (closedBall 0 1)) (hF₂ : ContDiffOn ℝ 2 F (closedBall 0 (1 / 2))) :
    ∃ (L : ℂ →L[ℝ] ℂ) (C : ℝ),
      ∀ z ∈ closedBall 0 1, ‖F z - F 0 - L z‖ ≤ C * ‖z‖ ^ 2 := by
  let B : Set ℂ := closedBall 0 (1 / 2)
  let df := fderivWithin ℝ F B
  have hB : Convex ℝ B := convex_closedBall 0 _
  have h0 : (0 : ℂ) ∈ B := mem_closedBall_self (by norm_num)
  have hU : UniqueDiffOn ℝ B := uniqueDiffOn_convex hB
    ⟨0, interior_maximal ball_subset_closedBall isOpen_ball (mem_ball_self (by norm_num))⟩
  have hdf : ContDiffOn ℝ 1 df B :=
    fun z hz => (hF₂ z hz).fderivWithin_right hU (by norm_num) hz
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).exists_bound_of_continuousOn
    (hdf.continuousOn_fderivWithin hU le_rfl)
  let L : ℂ →L[ℝ] ℂ := df 0
  obtain ⟨C₁, hC₁⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    ((hF.sub continuousOn_const).sub L.continuous.continuousOn)
  let C := max (max C₀ 0) (4 * max C₁ 0)
  have hC : 0 ≤ C := le_trans (le_max_right C₀ 0) (le_max_left _ _)
  refine ⟨L, C, fun z hz => ?_⟩
  by_cases h : ‖z‖ ≤ 1 / 2
  · let T := closedBall (0 : ℂ) ‖z‖
    have hTB : T ⊆ B := closedBall_subset_closedBall h
    have hder (w : ℂ) (hw : w ∈ T) : HasFDerivWithinAt F (df w) T w :=
      ((hF₂.differentiableOn (by norm_num) w (hTB hw)).hasFDerivWithinAt).mono hTB
    have hbound (w : ℂ) (hw : w ∈ T) : ‖df w - L‖ ≤ C * ‖z‖ := by
      have hw' : ‖w‖ ≤ ‖z‖ := by simpa [T, mem_closedBall, dist_zero_right] using hw
      calc
        ‖df w - L‖ ≤ C₀ * ‖w‖ := by
          simpa only [L, sub_zero] using hB.norm_image_sub_le_of_norm_fderivWithin_le
            (hdf.differentiableOn one_ne_zero) hC₀ h0 (hTB hw)
        _ ≤ C * ‖w‖ := mul_le_mul_of_nonneg_right
          ((le_max_left C₀ 0).trans (le_max_left _ _)) (norm_nonneg w)
        _ ≤ _ := mul_le_mul_of_nonneg_left hw' hC
    simpa only [sub_zero, pow_two, mul_assoc] using
      (convex_closedBall (0 : ℂ) ‖z‖).norm_image_sub_le_of_norm_hasFDerivWithin_le'
        hder hbound (mem_closedBall_self (norm_nonneg z)) (by simp [T, mem_closedBall])
  · have hlarge : 1 ≤ 4 * ‖z‖ ^ 2 := by
      have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (le_of_not_ge h) 2
      linarith
    calc
      ‖F z - F 0 - L z‖ ≤ max C₁ 0 := (hC₁ z hz).trans (le_max_left _ _)
      _ ≤ max C₁ 0 * (4 * ‖z‖ ^ 2) := le_mul_of_one_le_right (le_max_right _ _) hlarge
      _ = (4 * max C₁ 0) * ‖z‖ ^ 2 := by ring
      _ ≤ C * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

private theorem realLinear_eq_mul_add_star (L : ℂ →L[ℝ] ℂ) :
    ∃ b c : ℂ, ∀ z : ℂ, L z = b * z + c * star z := by
  refine ⟨(1 / 2 : ℝ) • (L 1 - Complex.I * L Complex.I),
    (1 / 2 : ℝ) • (L 1 + Complex.I * L Complex.I), fun z => ?_⟩
  have hz : z.re • (1 : ℂ) + z.im • Complex.I = z := by
    apply Complex.ext <;> simp
  conv_lhs => rw [← hz, map_add, map_smul, map_smul]
  apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im] <;> ring

private theorem integral_polarPhase_mul_linear_eq_zero (L : ℂ →L[ℝ] ℂ)
    {d : ℤ} (hd : d.natAbs ≠ 1) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), polarPhase d θ * L (polarPhase 1 θ) = 0 := by
  have hpos : d + 1 ≠ 0 := by
    intro h
    have : d = -1 := by omega
    exact hd (by simp [this])
  have hneg : d + -1 ≠ 0 := by
    intro h
    have : d = 1 := by omega
    exact hd (by simp [this])
  obtain ⟨b, c, hL⟩ := realLinear_eq_mul_add_star L
  simp_rw [hL, star_polarPhase_one, mul_add, mul_left_comm (polarPhase d _), polarPhase_mul]
  rw [intervalIntegral.integral_add
    (((continuous_polarPhase (d + 1)).const_mul b).intervalIntegrable _ _)
    (((continuous_polarPhase (d + -1)).const_mul c).intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_const_mul,
    integral_polarPhase_eq_zero hpos, integral_polarPhase_eq_zero hneg, mul_zero, add_zero]

/-- The reciprocal complex gamma factor regularizes the complex polar Mellin integral.
The continuous amplitude is twice continuously differentiable on the smaller disk. -/
def KPComplexPolarMellinContinuationStatement : Prop :=
  ∀ (n : ℕ) (d : ℤ) (F : ℂ → ℂ), ContinuousOn F (closedBall 0 1) →
    ContDiffOn ℝ 2 F (closedBall 0 (1 / 2)) →
    ∃ R : ℂ → ℂ, DifferentiableOn ℂ R {u | -1 < u.re} ∧
      ∀ u : ℂ, 0 < u.re →
        R u = gammaComplex.denominator ((n : ℂ) * (u + (d.natAbs : ℂ) / 2)) *
          mellin ((Ioc 0 1).indicator (complexAngularAverage d F)) (2 * u)

/-- In angular frequency zero, the value at zero is the constant angular average
times the derivative of the reciprocal complex gamma factor in the Mellin variable. -/
theorem kpComplexPolarMellinContinuation_with_value :
    ∀ (n : ℕ) (d : ℤ) (F : ℂ → ℂ), ContinuousOn F (closedBall 0 1) →
      ContDiffOn ℝ 2 F (closedBall 0 (1 / 2)) →
      ∃ R : ℂ → ℂ, DifferentiableOn ℂ R {u | -1 < u.re} ∧
        (∀ u : ℂ, 0 < u.re →
          R u = gammaComplex.denominator ((n : ℂ) * (u + (d.natAbs : ℂ) / 2)) *
            mellin ((Ioc 0 1).indicator (complexAngularAverage d F)) (2 * u)) ∧
        (d = 0 → R 0 = (n : ℂ) / 4 * (2 * (Real.pi : ℂ) * F 0)) := by
  intro n d F hF hF₂
  obtain ⟨L, C, hC⟩ := exists_quadratic_remainder hF hF₂
  let A := complexAngularAverage d F
  let b := 2 * Real.pi
  let a₀ := ∫ θ in (0 : ℝ)..b, polarPhase d θ * F 0
  let a₁ := ∫ θ in (0 : ℝ)..b, polarPhase d θ * L (polarPhase 1 θ)
  let a : Fin 2 → ℂ := ![a₀, a₁]
  have hrem : TruncatedMellin.remainder A a =
      (Ioc 0 1).indicator (fun t => A t - (a₀ + t • a₁)) := by
    simp only [TruncatedMellin.remainder, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
      pow_zero, pow_one, a, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.real_smul, smul_eq_mul, one_mul]
  have hAloc : LocallyIntegrableOn (TruncatedMellin.remainder A a) (Ioi 0) := by
    rw [hrem]
    have hcont : ContinuousOn (fun t : ℝ => A t - (a₀ + t • a₁)) (Icc 0 1) :=
      (continuousOn_complexAngularAverage hF d).sub
        (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
    have hi : Integrable ((Ioc 0 1).indicator (fun t => A t - (a₀ + t • a₁))) :=
      ((hcont.integrableOn_compact isCompact_Icc).mono_set
        Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc
    exact hi.locallyIntegrable.locallyIntegrableOn _
  have hbound (t : ℝ) (ht : t ∈ Ioc 0 1) :
      ‖TruncatedMellin.remainder A a t‖ ≤ C * |b - 0| * t ^ 2 := by
    have ht' := Ioc_subset_Icc_self ht
    have hFθ := continuous_angleIntegrand hF d ht'
    have h₀ : Continuous (fun θ : ℝ => polarPhase d θ * F 0) :=
      (continuous_polarPhase d).mul continuous_const
    have h₁ : Continuous (fun θ : ℝ => polarPhase d θ * L (polarPhase 1 θ)) :=
      (continuous_polarPhase d).mul (L.continuous.comp (continuous_polarPhase 1))
    have heq : A t - (a₀ + t • a₁) =
        ∫ θ in (0 : ℝ)..b,
          polarPhase d θ * (F (t • polarPhase 1 θ) - F 0 - L (t • polarPhase 1 θ)) := by
      simp only [map_smul, mul_sub, mul_smul_comm]
      have hsub := intervalIntegral.integral_sub
        ((hFθ.sub h₀).intervalIntegrable (μ := volume) 0 b)
        ((h₁.const_smul t).intervalIntegrable (μ := volume) 0 b)
      simp only [Pi.sub_apply, Pi.smul_apply] at hsub
      rw [hsub, intervalIntegral.integral_sub (hFθ.intervalIntegrable _ _) (h₀.intervalIntegrable _ _),
        intervalIntegral.integral_smul]
      change A t - (a₀ + t • a₁) = A t - a₀ - t • a₁
      abel
    rw [hrem, indicator_of_mem ht, heq]
    calc
      _ ≤ (C * t ^ 2) * |b - 0| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro θ _
        simpa only [norm_mul, norm_polarPhase, one_mul, norm_smul, mul_one,
          Real.norm_eq_abs, abs_of_nonneg ht'.1] using hC _ (polar_mem_closedBall ht' θ)
      _ = _ := by ring
  let D : ℂ → ℂ := fun s => gammaComplex.denominator ((n : ℂ) * (s + d.natAbs) / 2)
  have hD : Differentiable ℂ D := gammaComplex.entire.comp
    (((differentiable_id.add_const (d.natAbs : ℂ)).const_mul (n : ℂ)).div_const 2)
  have hγ : gammaComplex.denominator 0 = 0 := (gammaComplex_isPole 0).mpr ⟨0, by simp⟩
  have hzero (j : Fin 2) (hj : a j ≠ 0) : D (-(j.val : ℂ)) = 0 := by
    fin_cases j
    · have hd : d = 0 := by
        by_contra hn
        apply hj
        change a₀ = 0
        dsimp only [a₀]
        rw [intervalIntegral.integral_mul_const, integral_polarPhase_eq_zero hn, zero_mul]
      simpa [D, hd] using hγ
    · have hd : d.natAbs = 1 := by
        by_contra hn
        exact hj (integral_polarPhase_mul_linear_eq_zero L hn)
      simpa [D, hd] using hγ
  obtain ⟨G, hG, hGeq, hG0⟩ :=
    exists_mul_truncatedMellin_extension_with_value hD hzero hAloc hbound
  refine ⟨fun u => G (2 * u), hG.comp (differentiable_id.const_mul 2).differentiableOn ?_, ?_, ?_⟩
  · intro u hu
    change -((2 : ℕ) : ℝ) < ((2 : ℂ) * u).re
    norm_num [Complex.mul_re]
    change (-1 : ℝ) < u.re at hu
    linarith
  · intro u hu
    change G (2 * u) = _
    rw [hGeq (2 * u) (by simpa [Complex.mul_re] using hu)]
    congr 1
    dsimp only [D]
    congr 1
    ring
  · intro hd0
    subst d
    have hD0 : D 0 = 0 := by simpa [D] using hγ
    have hΓ : gammaComplex.denominator 1 = (Real.pi : ℂ) := by
      change (Complex.Gammaℂ 1)⁻¹ = _
      rw [Complex.Gammaℂ_one, one_div, inv_inv]
    have hlin := ((hasDerivAt_id (0 : ℂ)).const_mul (n : ℂ)).div_const 2
    have hshift := (gammaComplex.entire ((n : ℂ) * 0 / 2 + 1)).hasDerivAt.comp (0 : ℂ)
      (hlin.add_const 1)
    have hd := (hlin.mul hshift).div_const (2 * (Real.pi : ℂ))
    have heq : D = fun s => (n : ℂ) * s / 2 *
        gammaComplex.denominator ((n : ℂ) * s / 2 + 1) / (2 * (Real.pi : ℂ)) := by
      funext s
      simpa only [D, Int.natAbs_zero, Nat.cast_zero, add_zero] using
        gammaComplex_denominator_recurrence ((n : ℂ) * s / 2)
    have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hderiv : deriv D 0 = (n : ℂ) / 4 := by
      rw [heq]
      refine hd.deriv.trans ?_
      simp [Function.comp_apply, id, hΓ]
      field_simp [hπ]
      ring
    change G (2 * 0) = _
    rw [mul_zero, hG0 (by decide) hD0, hderiv]
    change (n : ℂ) / 4 * a₀ = _
    simp [a₀, b, polarPhase, intervalIntegral.integral_const, Complex.real_smul]

/-- The constant and linear angular coefficients select orders zero and one respectively. -/
theorem kpComplexPolarMellinContinuation : KPComplexPolarMellinContinuationStatement := by
  intro n d F hF hF₂
  obtain ⟨R, hR, hval, _⟩ := kpComplexPolarMellinContinuation_with_value n d F hF hF₂
  exact ⟨R, hR, hval⟩

end Langlands.KazhdanPatterson
