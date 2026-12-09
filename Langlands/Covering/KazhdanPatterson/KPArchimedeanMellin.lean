import Langlands.Analysis.Meromorphic.TruncatedMellinNumerator
import Langlands.LocalFactor.Archimedean.GammaSimplePoles
import Langlands.Representation.NormalizedIntertwining.Archimedean.SmoothRealAngleKernel
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! # Mellin cancellation for the archimedean rank-one intertwining integral -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Set
open LocalFactor.Archimedean
open NormalizedIntertwining.Archimedean.RealRankOneFourier
open scoped Topology

/-- An entire multiplier that vanishes at each pole supplied by a nonzero Taylor coefficient
regularizes the truncated Mellin transform. At a zero of the multiplier at the origin the value
is its derivative times the constant Taylor coefficient. -/
theorem exists_mul_truncatedMellin_extension_with_value
    {N : ℕ} {f : ℝ → ℂ} {a : Fin N → ℂ} {C : ℝ}
    {D : ℂ → ℂ} (hD : Differentiable ℂ D)
    (hzero : ∀ j, a j ≠ 0 → D (-(j.val : ℂ)) = 0)
    (hlocal : LocallyIntegrableOn (TruncatedMellin.remainder f a) (Ioi 0))
    (hbound : ∀ t ∈ Ioc (0 : ℝ) 1, ‖TruncatedMellin.remainder f a t‖ ≤ C * t ^ N) :
    ∃ R : ℂ → ℂ, DifferentiableOn ℂ R {s | -(N : ℝ) < s.re} ∧
      (∀ s : ℂ, 0 < s.re → R s = D s * mellin ((Ioc 0 1).indicator f) s) ∧
      (∀ hN : 0 < N, D 0 = 0 → R 0 = deriv D 0 * a ⟨0, hN⟩) := by
  let q (j : Fin N) : ℂ → ℂ := dslope D (-(j.val : ℂ))
  have hq (j : Fin N) : Differentiable ℂ (q j) := by
    rw [← differentiableOn_univ]
    exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr hD.differentiableOn
  refine ⟨fun s => D s * mellin (TruncatedMellin.remainder f a) s + ∑ j, q j s * a j, ?_, ?_, ?_⟩
  · exact (hD.differentiableOn.mul
      (TruncatedMellin.differentiableOn_mellin_remainder hlocal hbound)).add
      (Differentiable.fun_sum (u := Finset.univ) fun j _ => (hq j).mul_const (a j)).differentiableOn
  · intro s hs
    let P := TruncatedMellin.denominator N s
    have hj (j : Fin N) : s + (j.val : ℂ) ≠ 0 := by
      intro h
      have hr := congrArg Complex.re h
      simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hr
      exact (add_pos_of_pos_of_nonneg hs (Nat.cast_nonneg j.val)).ne' hr
    have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hj j
    have hN := TruncatedMellin.numerator_eq_smul_mellin hlocal hbound hs
    change TruncatedMellin.numerator f a s = P * mellin ((Ioc 0 1).indicator f) s at hN
    apply mul_left_cancel₀ hP
    rw [mul_left_comm P (D s), ← hN]
    change P * (D s * mellin (TruncatedMellin.remainder f a) s + ∑ j, q j s * a j) =
      D s * (P * mellin (TruncatedMellin.remainder f a) s +
        ∑ j, (∏ i ∈ Finset.univ.erase j, (s + (i.val : ℂ))) * a j)
    rw [mul_add, mul_add, mul_left_comm P, Finset.mul_sum, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj'
    by_cases ha : a j = 0
    · simp [ha]
    have he : (s + (j.val : ℂ)) * q j s = D s := by
      simpa only [q, sub_neg_eq_add, smul_eq_mul] using sub_smul_dslope_of_zero (hzero j ha) s
    have hp : P =
        (∏ i ∈ Finset.univ.erase j, (s + (i.val : ℂ))) * (s + (j.val : ℂ)) :=
      (Finset.prod_erase_mul _ _ hj').symm
    rw [hp, mul_assoc _ (s + (j.val : ℂ)), ← mul_assoc (s + (j.val : ℂ)), he, mul_left_comm]
  · intro hN hD0
    let j₀ : Fin N := ⟨0, hN⟩
    change D 0 * mellin (TruncatedMellin.remainder f a) 0 + (∑ j, q j 0 * a j) =
      deriv D 0 * a j₀
    rw [hD0, zero_mul, zero_add, Finset.sum_eq_single j₀]
    · simp [q, j₀, dslope_same]
    · intro j _ hj
      by_cases ha : a j = 0
      · simp [ha]
      have hj' : j.val ≠ 0 := fun h => hj (Fin.ext h)
      have hq0 : (j.val : ℂ) * q j 0 = 0 := by
        simpa only [q, sub_neg_eq_add, zero_add, smul_eq_mul, hD0]
          using sub_smul_dslope_of_zero (hzero j ha) (0 : ℂ)
      rw [(mul_eq_zero.mp hq0).resolve_left (Nat.cast_ne_zero.mpr hj'), zero_mul]
    · simp

/-- An entire multiplier that vanishes at each pole supplied by a nonzero Taylor coefficient
regularizes the truncated Mellin transform on the half-plane of the Taylor remainder. -/
theorem exists_mul_truncatedMellin_extension {N : ℕ} {f : ℝ → ℂ} {a : Fin N → ℂ} {C : ℝ}
    {D : ℂ → ℂ} (hD : Differentiable ℂ D)
    (hzero : ∀ j, a j ≠ 0 → D (-(j.val : ℂ)) = 0)
    (hlocal : LocallyIntegrableOn (TruncatedMellin.remainder f a) (Ioi 0))
    (hbound : ∀ t ∈ Ioc (0 : ℝ) 1, ‖TruncatedMellin.remainder f a t‖ ≤ C * t ^ N) :
    ∃ R : ℂ → ℂ, DifferentiableOn ℂ R {s | -(N : ℝ) < s.re} ∧
      ∀ s : ℂ, 0 < s.re → R s = D s * mellin ((Ioc 0 1).indicator f) s := by
  obtain ⟨R, hR, hval, _⟩ :=
    exists_mul_truncatedMellin_extension_with_value hD hzero hlocal hbound
  exact ⟨R, hR, hval⟩

private theorem differentiable_middleAngleIntegral {F : ℝ → ℂ} (hF : Continuous F) :
    Differentiable ℂ (middleIntegral F) := by
  let a : ℝ := Real.pi / 6
  let b : ℝ := Real.pi - a
  have hab : a ≤ b := by dsimp [a, b]; linarith [Real.pi_pos]
  have hsin (t : ℝ) (ht : t ∈ Icc a b) : 0 < Real.sin t := by
    apply Real.sin_pos_of_mem_Ioo
    exact ⟨(by dsimp [a] at *; linarith [ht.1, Real.pi_pos]),
      (by dsimp [a, b] at *; linarith [ht.2, Real.pi_pos])⟩
  let G (u : ℂ) (t : ℝ) : ℂ := (Real.sin t : ℂ) ^ (u - 1) * F t
  let G' (u : ℂ) (t : ℝ) : ℂ := G u t * Complex.log (Real.sin t)
  have hbase : Continuous (fun p : ℂ × ℝ => (Real.sin p.2 : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_snd)
  have hslit (p : ℂ × ℝ) (hp : p ∈ univ ×ˢ Icc a b) :
      (Real.sin p.2 : ℂ) ∈ Complex.slitPlane :=
    Complex.ofReal_mem_slitPlane.mpr (hsin p.2 hp.2)
  have hG : ContinuousOn (fun p : ℂ × ℝ => G p.1 p.2) (univ ×ˢ Icc a b) := by
    apply ContinuousOn.mul _ (hF.comp continuous_snd).continuousOn
    exact hbase.continuousOn.cpow ((continuous_fst.sub continuous_const).continuousOn) hslit
  have hG' : ContinuousOn (fun p : ℂ × ℝ => G' p.1 p.2) (univ ×ˢ Icc a b) :=
    hG.mul (hbase.continuousOn.clog hslit)
  have hsnd (u : ℂ) : MapsTo (fun t : ℝ => (u, t)) (Icc a b) (univ ×ˢ Icc a b) :=
    fun _ ht => ⟨mem_univ _, ht⟩
  have hslice (u : ℂ) : ContinuousOn (fun t : ℝ => (u, t)) (Icc a b) :=
    (continuous_const.prodMk continuous_id).continuousOn
  have hGcont (u : ℂ) : ContinuousOn (G u) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact ContinuousOn.comp' (g := fun p : ℂ × ℝ => G p.1 p.2)
      (f := fun t : ℝ => (u, t)) hG (hslice u) (hsnd u)
  have hG'cont (u : ℂ) : ContinuousOn (G' u) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact ContinuousOn.comp' (g := fun p : ℂ × ℝ => G' p.1 p.2)
      (f := fun t : ℝ => (u, t)) hG' (hslice u) (hsnd u)
  intro u
  obtain ⟨C, hC⟩ := ((isCompact_closedBall u 1).prod isCompact_Icc).exists_bound_of_continuousOn
    (hG'.mono (Set.prod_mono (subset_univ _) Subset.rfl))
  change DifferentiableAt ℂ (fun u => ∫ t in a..b, G u t) u
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := G') (bound := fun _ => C) (Metric.closedBall_mem_nhds u one_pos)
    (Eventually.of_forall fun z => ((hGcont z).mono uIoc_subset_uIcc).aestronglyMeasurable
      measurableSet_uIoc)
    ((hGcont u).intervalIntegrable)
    (((hG'cont u).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    (Eventually.of_forall fun t ht z hz => hC (z, t) ⟨hz, uIcc_of_le hab ▸ uIoc_subset_uIcc ht⟩)
    intervalIntegrable_const ?_).2.differentiableAt
  apply Eventually.of_forall
  intro t ht z _
  have ht' : t ∈ Icc a b := uIcc_of_le hab ▸ uIoc_subset_uIcc ht
  have hne : (Real.sin t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hsin t ht').ne'
  simpa only [G, G', id_eq, mul_one, mul_right_comm] using
    (((hasDerivAt_id z).sub_const 1).const_cpow (Or.inl hne)).mul_const (F t)

private theorem endpointAmplitude_zero {F : ℝ → ℂ} : endpointAmplitude F 0 = F 0 := by
  change ((Real.sqrt (1 - (0 / 2) ^ 2))⁻¹ : ℝ) • F (Real.arcsin (0 / 2)) = F 0
  simp

private theorem mellin_endpointAmplitude_convergent {F : ℝ → ℂ} (hF : Continuous F)
    {u : ℂ} (hu : 0 < u.re) :
    MellinConvergent ((Ioc 0 1).indicator (endpointAmplitude F)) u := by
  have hcont := (contDiffOn_endpointAmplitude (contDiff_zero.mpr hF)).continuousOn
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hr : -1 < (u - 1).re := by simp; linarith
  have hi := (intervalIntegral.intervalIntegrable_cpow' hr (a := 0) (b := 1)).1
  simp only [MellinConvergent, ← Set.indicator_smul, IntegrableOn,
    integrable_indicator_iff measurableSet_Ioc, Measure.restrict_restrict_of_subset
      Ioc_subset_Ioi_self]
  have hpow : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (u - 1)) (Ioc 0 1) :=
    fun t ht => (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr ht.1.ne')).continuousWithinAt
  refine (hi.norm.mul_const (max C 0)).mono'
    ((hpow.smul (hcont.mono Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioc)
    ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht => ?_))
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left ((hC t (Ioc_subset_Icc_self ht)).trans (le_max_left _ _))
    (norm_nonneg _)

/-- The reciprocal real gamma factor regularizes the real angle integral. For odd parity,
the two limiting amplitudes at the endpoints cancel. -/
def KPRealAngleMellinContinuationStatement : Prop :=
  ∀ (n : ℕ) (p : Fin 2) (F : ℝ → ℂ), ContDiff ℝ 1 F →
    (p ≠ 0 → F 0 + F Real.pi = 0) →
    ∃ R : ℂ → ℂ, DifferentiableOn ℂ R {u | -1 < u.re} ∧
      ∀ u : ℂ, 0 < u.re →
        R u = gammaReal.denominator (n * u + p.val) *
          ∫ θ in Ioo 0 Real.pi, angleIntegrand F u θ

/-- In even parity, the value at zero is the sum of the two endpoint amplitudes
times the derivative of the reciprocal real gamma factor. -/
theorem kpRealAngleMellinContinuation_with_value :
    ∀ (n : ℕ) (p : Fin 2) (F : ℝ → ℂ), ContDiff ℝ 1 F →
      (p ≠ 0 → F 0 + F Real.pi = 0) →
      ∃ R : ℂ → ℂ, DifferentiableOn ℂ R {u | -1 < u.re} ∧
        (∀ u : ℂ, 0 < u.re →
          R u = gammaReal.denominator (n * u + p.val) *
            ∫ θ in Ioo 0 Real.pi, angleIntegrand F u θ) ∧
        (p = 0 → R 0 = (n : ℂ) / 2 * (F 0 + F Real.pi)) := by
  intro n p F hF hp
  let F' : ℝ → ℂ := fun θ => F (Real.pi - θ)
  have hF' : ContDiff ℝ 1 F' := hF.comp (contDiff_const.sub contDiff_id)
  let A : ℝ → ℂ := fun t => endpointAmplitude F t + endpointAmplitude F' t
  have hA : ContDiffOn ℝ 1 A (Icc 0 1) :=
    (contDiffOn_endpointAmplitude hF).add (contDiffOn_endpointAmplitude hF')
  let a : Fin 1 → ℂ := fun _ => A 0
  have hrem : TruncatedMellin.remainder A a = (Ioc 0 1).indicator (fun t => A t - A 0) := by
    simp only [TruncatedMellin.remainder, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul, a]
  have haloc : LocallyIntegrableOn (TruncatedMellin.remainder A a) (Ioi 0) := by
    rw [hrem]
    have hi : Integrable ((Ioc 0 1).indicator (fun t => A t - A 0)) :=
      ((hA.continuousOn.sub continuousOn_const).integrableOn_compact
        isCompact_Icc |>.mono_set Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc
    exact hi.locallyIntegrable.locallyIntegrableOn _
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hA.continuousOn_derivWithin (uniqueDiffOn_Icc (by norm_num)) le_rfl)
  have hbound : ∀ t ∈ Ioc (0 : ℝ) 1, ‖TruncatedMellin.remainder A a t‖ ≤ C * t ^ 1 := by
    intro t ht
    rw [hrem, indicator_of_mem ht, pow_one]
    simpa only [sub_zero] using norm_image_sub_le_of_norm_deriv_le_segment
      (hA.differentiableOn one_ne_zero) (fun x hx => hC x (Ico_subset_Icc_self hx))
      t (Ioc_subset_Icc_self ht)
  let D : ℂ → ℂ := fun u => gammaReal.denominator (n * u + p.val)
  have hD : Differentiable ℂ D :=
    gammaReal.entire.comp ((differentiable_id.const_mul (n : ℂ)).add_const (p.val : ℂ))
  have hzero (j : Fin 1) (hj : a j ≠ 0) : D (-(j.val : ℂ)) = 0 := by
    have hp' : p = 0 := by
      by_contra h
      apply hj
      change endpointAmplitude F 0 + endpointAmplitude F' 0 = 0
      simpa only [endpointAmplitude_zero, F', sub_zero] using hp h
    have hj' : j = 0 := Fin.eq_zero j
    subst p j
    simp only [D, Fin.val_zero, Nat.cast_zero, neg_zero, mul_zero, add_zero]
    exact (gammaReal_isPole 0).mpr ⟨0, by simp⟩
  obtain ⟨M, hM, hMeq, hM0⟩ :=
    exists_mul_truncatedMellin_extension_with_value hD hzero haloc hbound
  let Q : ℂ → ℂ := fun u => (1 / 2 : ℂ) ^ u
  have hQ : Differentiable ℂ Q :=
    differentiable_id.const_cpow (Or.inl (by norm_num : (1 / 2 : ℂ) ≠ 0))
  refine ⟨fun u => D u * middleIntegral F u + Q u * M u, ?_, ?_, ?_⟩
  · exact ((hD.mul (differentiable_middleAngleIntegral hF.continuous)).differentiableOn).add
      (hQ.differentiableOn.mul (by simpa only [Nat.cast_one] using hM))
  · intro u hu
    change D u * middleIntegral F u + Q u * M u = D u * _
    rw [hMeq u hu, angle_integral_eq_mellin F hF.continuous hu]
    have hm := (hasMellin_add (mellin_endpointAmplitude_convergent hF.continuous hu)
      (mellin_endpointAmplitude_convergent hF'.continuous hu)).2
    rw [show (Ioc 0 1).indicator A = fun t =>
      (Ioc 0 1).indicator (endpointAmplitude F) t +
        (Ioc 0 1).indicator (endpointAmplitude F') t from
      funext fun t => by by_cases ht : t ∈ Ioc (0 : ℝ) 1 <;> simp [A, ht], hm]
    change D u * middleIntegral F u + Q u * _ = D u * (middleIntegral F u + Q u * _)
    ring
  · intro hp0
    subst p
    have hD0 : D 0 = 0 := by
      simp only [D, Fin.val_zero, Nat.cast_zero, mul_zero, add_zero]
      exact (gammaReal_isPole 0).mpr ⟨0, by simp⟩
    have hΓ : gammaReal.denominator 2 = (Real.pi : ℂ) := by
      change (Complex.Gammaℝ 2)⁻¹ = _
      rw [Complex.Gammaℝ_def, show (2 : ℂ) / 2 = 1 by norm_num,
        show -(2 : ℂ) / 2 = -1 by norm_num, Complex.Gamma_one,
        mul_one, Complex.cpow_neg_one, inv_inv]
    have hshift := (gammaReal.entire ((n : ℂ) * 0 + 2)).hasDerivAt.comp (0 : ℂ)
      (((hasDerivAt_id (0 : ℂ)).const_mul (n : ℂ)).add_const 2)
    have hd := (((hasDerivAt_id (0 : ℂ)).const_mul (n : ℂ)).mul hshift).div_const
      (2 * (Real.pi : ℂ))
    have heq : D = fun u => (n : ℂ) * u *
        gammaReal.denominator ((n : ℂ) * u + 2) / (2 * (Real.pi : ℂ)) := by
      funext u
      simpa only [D, Fin.val_zero, Nat.cast_zero, add_zero] using
        gammaReal_denominator_recurrence ((n : ℂ) * u)
    have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hderiv : deriv D 0 = (n : ℂ) / 2 := by
      rw [heq]
      refine hd.deriv.trans ?_
      simp [Function.comp_apply, id, hΓ]
      field_simp [hπ]
    change D 0 * middleIntegral F 0 + Q 0 * M 0 = _
    rw [hD0, zero_mul, zero_add, hM0 (by decide) hD0, hderiv]
    simp [Q, a, A, F', endpointAmplitude_zero]

/-- Holomorphic continuation on the half-plane of the first-order endpoint remainders. -/
theorem kpRealAngleMellinContinuation : KPRealAngleMellinContinuationStatement := by
  intro n p F hF hp
  obtain ⟨R, hR, hval, _⟩ := kpRealAngleMellinContinuation_with_value n p F hF hp
  exact ⟨R, hR, hval⟩

end Langlands.KazhdanPatterson
