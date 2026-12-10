import Langlands.Covering.KazhdanPatterson.KPComplexPolarMellin

/-! # Banach-valued normalization of the complex polar integral -/

noncomputable section

set_option autoImplicit false

namespace Langlands.TruncatedMellin

open MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- An entire multiplier vanishing at each nonzero Taylor term's pole regularizes
the truncated Mellin integral with values in a complex Banach space. -/
theorem exists_smul_truncatedMellin_extension_with_value
    {N : ℕ} {f : ℝ → E} {a : Fin N → E} {C : ℝ}
    {D : ℂ → ℂ} (hD : Differentiable ℂ D)
    (hzero : ∀ j, a j ≠ 0 → D (-(j.val : ℂ)) = 0)
    (hlocal : LocallyIntegrableOn (remainder f a) (Ioi 0))
    (hbound : ∀ t ∈ Ioc (0 : ℝ) 1, ‖remainder f a t‖ ≤ C * t ^ N) :
    ∃ R : ℂ → E, DifferentiableOn ℂ R {s | -(N : ℝ) < s.re} ∧
      (∀ s : ℂ, 0 < s.re → R s = D s • mellin ((Ioc 0 1).indicator f) s) ∧
      (∀ hN : 0 < N, D 0 = 0 → R 0 = deriv D 0 • a ⟨0, hN⟩) := by
  let q (j : Fin N) : ℂ → ℂ := dslope D (-(j.val : ℂ))
  have hq (j : Fin N) : Differentiable ℂ (q j) := by
    rw [← differentiableOn_univ]
    exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr hD.differentiableOn
  refine ⟨fun s => D s • mellin (remainder f a) s + ∑ j, q j s • a j, ?_, ?_, ?_⟩
  · exact (hD.differentiableOn.smul (differentiableOn_mellin_remainder hlocal hbound)).add
      (Differentiable.fun_sum (u := Finset.univ) fun j _ => (hq j).smul_const (a j)).differentiableOn
  · intro s hs
    let P := denominator N s
    have hj (j : Fin N) : s + (j.val : ℂ) ≠ 0 := by
      intro h
      have hr := congrArg Complex.re h
      simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hr
      exact (add_pos_of_pos_of_nonneg hs (Nat.cast_nonneg j.val)).ne' hr
    have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hj j
    apply smul_right_injective E hP
    change P • (D s • mellin (remainder f a) s + ∑ j, q j s • a j) =
      P • (D s • mellin ((Ioc 0 1).indicator f) s)
    rw [smul_comm P (D s), ← numerator_eq_smul_mellin hlocal hbound hs]
    change P • (D s • mellin (remainder f a) s + ∑ j, q j s • a j) =
      D s • (P • mellin (remainder f a) s +
        ∑ j, (∏ i ∈ Finset.univ.erase j, (s + (i.val : ℂ))) • a j)
    rw [smul_add, smul_add, smul_comm P (D s), Finset.smul_sum, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj' => ?_
    by_cases ha : a j = 0
    · simp [ha]
    have he : (s + (j.val : ℂ)) * q j s = D s := by
      simpa only [q, sub_neg_eq_add, smul_eq_mul] using sub_smul_dslope_of_zero (hzero j ha) s
    have hp : P =
        (∏ i ∈ Finset.univ.erase j, (s + (i.val : ℂ))) * (s + (j.val : ℂ)) :=
      (Finset.prod_erase_mul _ _ hj').symm
    rw [← mul_smul, ← mul_smul, hp, mul_assoc, he, mul_comm]
  · intro hN hD0
    let j₀ : Fin N := ⟨0, hN⟩
    change D 0 • mellin (remainder f a) 0 + (∑ j, q j 0 • a j) =
      deriv D 0 • a j₀
    rw [hD0, zero_smul, zero_add, Finset.sum_eq_single j₀]
    · simp [q, j₀, dslope_same]
    · intro j _ hj
      by_cases ha : a j = 0
      · simp [ha]
      have hj' : j.val ≠ 0 := fun h => hj (Fin.ext h)
      have hq0 : (j.val : ℂ) * q j 0 = 0 := by
        simpa only [q, sub_neg_eq_add, zero_add, smul_eq_mul, hD0]
          using sub_smul_dslope_of_zero (hzero j ha) (0 : ℂ)
      rw [(mul_eq_zero.mp hq0).resolve_left (Nat.cast_ne_zero.mpr hj'), zero_smul]
    · simp

end Langlands.TruncatedMellin

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Metric Set
open LocalFactor.Archimedean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The angular Fourier average of a disk amplitude with values in a complex Banach space. -/
def banachComplexAngularAverage (d : ℤ) (F : ℂ → E) (t : ℝ) : E :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi), polarPhase d θ • F (t • polarPhase 1 θ)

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

private theorem polar_mem_closedBall {t : ℝ} (ht : t ∈ Icc 0 1) (θ : ℝ) :
    t • polarPhase 1 θ ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall, dist_zero_right, norm_smul, norm_polarPhase, mul_one, Real.norm_eq_abs,
    abs_of_nonneg ht.1]
  exact ht.2

private theorem continuous_polarIntegrand {F : ℂ → E}
    (hF : ContinuousOn F (closedBall 0 1)) (d : ℤ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    Continuous (fun θ : ℝ => polarPhase d θ • F (t • polarPhase 1 θ)) := by
  apply (continuous_polarPhase d).smul
  rw [← continuousOn_univ]
  exact ContinuousOn.comp' (g := F) (f := fun θ : ℝ => t • polarPhase 1 θ) hF
    ((continuous_polarPhase 1).const_smul t).continuousOn
    (fun θ _ => polar_mem_closedBall ht θ)

private theorem continuousOn_banachComplexAngularAverage {F : ℂ → E}
    (hF : ContinuousOn F (closedBall 0 1)) (d : ℤ) :
    ContinuousOn (banachComplexAngularAverage d F) (Icc 0 1) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hF
  have hb : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  unfold banachComplexAngularAverage
  simp only [intervalIntegral.integral_of_le hb]
  refine continuousOn_of_dominated (bound := fun _ => C)
    (fun t ht => (continuous_polarIntegrand hF d ht).aestronglyMeasurable)
    (fun t ht => Eventually.of_forall fun θ => ?_) (integrable_const C)
    (Eventually.of_forall fun θ => ?_)
  · simpa only [norm_smul, norm_polarPhase, one_mul] using hC _ (polar_mem_closedBall ht θ)
  · apply ContinuousOn.smul continuousOn_const
    exact ContinuousOn.comp' (g := F) (f := fun t : ℝ => t • polarPhase 1 θ) hF
      (continuous_id.smul continuous_const).continuousOn
      (fun _ ht => polar_mem_closedBall ht θ)

private theorem exists_quadratic_remainder {F : ℂ → E}
    (hF : ContinuousOn F (closedBall 0 1)) (hF₂ : ContDiffOn ℝ 2 F (closedBall 0 (1 / 2))) :
    ∃ (L : ℂ →L[ℝ] E) (C : ℝ),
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
  let L : ℂ →L[ℝ] E := df 0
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

private theorem realLinear_eq_smul_add_star (L : ℂ →L[ℝ] E) :
    ∃ v w : E, ∀ z : ℂ, L z = z • v + star z • w := by
  refine ⟨(1 / 2 : ℂ) • (L 1 - Complex.I • L Complex.I),
    (1 / 2 : ℂ) • (L 1 + Complex.I • L Complex.I), fun z => ?_⟩
  have hz : z.re • (1 : ℂ) + z.im • Complex.I = z := by
    apply Complex.ext <;> simp
  have hL : L z = (z.re : ℂ) • L 1 + (z.im : ℂ) • L Complex.I := by
    conv_lhs => rw [← hz, map_add, map_smul, map_smul]
    have hsmul (r : ℝ) (x : E) : (r : ℂ) • x = r • x :=
      IsScalarTower.algebraMap_smul ℂ r x
    rw [hsmul, hsmul]
  have hre : z * (1 / 2) + star z * (1 / 2) = (z.re : ℂ) := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
    ring
  have him : star z * (1 / 2) * Complex.I - z * (1 / 2) * Complex.I = (z.im : ℂ) := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
    ring
  rw [hL, ← hre, ← him]
  simp only [smul_add, smul_sub, smul_smul, add_smul, sub_smul, mul_assoc]
  abel

private theorem integral_polarPhase_smul_linear_eq_zero [CompleteSpace E] (L : ℂ →L[ℝ] E)
    {d : ℤ} (hd : d.natAbs ≠ 1) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), polarPhase d θ • L (polarPhase 1 θ) = 0 := by
  have hpos : d + 1 ≠ 0 := by
    intro h
    have : d = -1 := by omega
    exact hd (by simp [this])
  have hneg : d + -1 ≠ 0 := by
    intro h
    have : d = 1 := by omega
    exact hd (by simp [this])
  obtain ⟨v, w, hL⟩ := realLinear_eq_smul_add_star L
  have hv : Continuous (fun θ => polarPhase (d + 1) θ • v) :=
    (continuous_polarPhase (d + 1)).smul continuous_const
  have hw : Continuous (fun θ => polarPhase (d + -1) θ • w) :=
    (continuous_polarPhase (d + -1)).smul continuous_const
  simp_rw [hL, star_polarPhase_one, smul_add, smul_smul, polarPhase_mul]
  rw [intervalIntegral.integral_add (hv.intervalIntegrable _ _) (hw.intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_smul_const,
    integral_polarPhase_eq_zero hpos, integral_polarPhase_eq_zero hneg, zero_smul, add_zero]

/-- The reciprocal complex gamma factor regularizes the polar Mellin transform of a
continuous disk amplitude with two continuous real derivatives on the smaller disk. -/
def KPBanachComplexPolarNormalizationStatement [CompleteSpace E] : Prop :=
  ∀ (n : ℕ) (d : ℤ) (F : ℂ → E), ContinuousOn F (closedBall 0 1) →
    ContDiffOn ℝ 2 F (closedBall 0 (1 / 2)) →
    ∃ R : ℂ → E, DifferentiableOn ℂ R {u | -1 < u.re} ∧
      ∀ u : ℂ, 0 < u.re →
        R u = gammaComplex.denominator ((n : ℂ) * (u + (d.natAbs : ℂ) / 2)) •
          mellin ((Ioc 0 1).indicator (banachComplexAngularAverage d F)) (2 * u)

theorem kpBanachComplexPolarNormalization_spec [CompleteSpace E] :
    KPBanachComplexPolarNormalizationStatement (E := E) := by
  intro n d F hF hF₂
  obtain ⟨L, C, hC⟩ := exists_quadratic_remainder hF hF₂
  let A := banachComplexAngularAverage d F
  let b := 2 * Real.pi
  let a₀ := ∫ θ in (0 : ℝ)..b, polarPhase d θ • F 0
  let a₁ := ∫ θ in (0 : ℝ)..b, polarPhase d θ • L (polarPhase 1 θ)
  let a : Fin 2 → E := ![a₀, a₁]
  have hrem : TruncatedMellin.remainder A a =
      (Ioc 0 1).indicator (fun t => A t - (a₀ + t • a₁)) := by
    simp only [TruncatedMellin.remainder, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
      pow_zero, pow_one, a, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul]
    rfl
  have hAloc : LocallyIntegrableOn (TruncatedMellin.remainder A a) (Ioi 0) := by
    rw [hrem]
    have hcont : ContinuousOn (fun t : ℝ => A t - (a₀ + t • a₁)) (Icc 0 1) :=
      (continuousOn_banachComplexAngularAverage hF d).sub
        (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
    exact ((hcont.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
      |>.integrable_indicator measurableSet_Ioc).locallyIntegrable.locallyIntegrableOn _
  have hbound (t : ℝ) (ht : t ∈ Ioc 0 1) :
      ‖TruncatedMellin.remainder A a t‖ ≤ C * |b - 0| * t ^ 2 := by
    have ht' := Ioc_subset_Icc_self ht
    have hFθ := continuous_polarIntegrand hF d ht'
    have h₀ : Continuous (fun θ : ℝ => polarPhase d θ • F 0) :=
      (continuous_polarPhase d).smul continuous_const
    have h₁ : Continuous (fun θ : ℝ => polarPhase d θ • L (polarPhase 1 θ)) :=
      (continuous_polarPhase d).smul (L.continuous.comp (continuous_polarPhase 1))
    have heq : A t - (a₀ + t • a₁) =
        ∫ θ in (0 : ℝ)..b,
          polarPhase d θ • (F (t • polarPhase 1 θ) - F 0 - L (t • polarPhase 1 θ)) := by
      simp only [map_smul, smul_sub, smul_comm (polarPhase d _) t]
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
        simpa only [norm_smul, norm_polarPhase, one_mul, mul_one,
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
        rw [intervalIntegral.integral_smul_const, integral_polarPhase_eq_zero hn, zero_smul]
      simpa [D, hd] using hγ
    · have hd : d.natAbs = 1 := by
        by_contra hn
        exact hj (integral_polarPhase_smul_linear_eq_zero L hn)
      simpa [D, hd] using hγ
  obtain ⟨G, hG, hGeq, _⟩ :=
    TruncatedMellin.exists_smul_truncatedMellin_extension_with_value hD hzero hAloc hbound
  refine ⟨fun u => G (2 * u), hG.comp (differentiable_id.const_mul 2).differentiableOn ?_, ?_⟩
  · intro u hu
    change (-1 : ℝ) < u.re at hu
    change -((2 : ℕ) : ℝ) < ((2 : ℂ) * u).re
    norm_num [Complex.mul_re]
    linarith
  · intro u hu
    change G (2 * u) = _
    rw [hGeq (2 * u) (by simpa [Complex.mul_re] using hu)]
    congr 1
    dsimp only [D]
    congr 1
    ring

end Langlands.KazhdanPatterson
