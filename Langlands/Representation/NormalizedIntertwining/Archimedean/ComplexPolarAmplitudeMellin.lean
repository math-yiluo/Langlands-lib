import Langlands.Analysis.Meromorphic.EndpointMellinNumerator
import Langlands.Analysis.SmoothIntervalIntegralOn
import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexRadialMellin
import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexRankOneMoments
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-! # Mellin continuation for a complex polar amplitude -/

open MeasureTheory Set
open scoped Real ContDiff ENNReal

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean.ComplexRankOne

open Langlands.Analysis (contDiffOn_intervalIntegral_with_fderiv)
open Langlands.TruncatedMellin (denominator endpointNumerator)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The polar expression of a weighted kernel at positive radius off the branch cut. -/
def HasPolarAmplitude (f : ℂ → E) (B : ℝ × ℝ → E) (u : ℂ) : Prop :=
  ∀ s ∈ Ioi (0 : ℝ), ∀ θ ∈ Ioo (-π) π,
    f (Complex.polarCoord.symm (s, θ)) =
      ((1 + s ^ 2 : ℝ) : ℂ) ^ (-u - 1) • B (radialParameter s, θ)

/-- The integral of an amplitude over the angular variable, without normalization. -/
def polarAmplitudeAverage (B : ℝ × ℝ → E) (t : ℝ) : E :=
  ∫ θ in Ioo (-π) π, B (t, θ)

private theorem continuous_complexPolarCoord_symm : Continuous Complex.polarCoord.symm := by
  have he : (Complex.polarCoord.symm : ℝ × ℝ → ℂ) =
      fun p => (p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * Complex.I) :=
    funext Complex.polarCoord_symm_apply
  rw [he]
  fun_prop

/-- A continuous polar amplitude on the compact radial and angular ranges gives an
integrable kernel in the initial half-plane. -/
theorem HasPolarAmplitude.integrable_of_aestronglyMeasurable
    {f : ℂ → E} {B : ℝ × ℝ → E} {u : ℂ}
    (h : HasPolarAmplitude f B u) (hf : AEStronglyMeasurable f volume)
    (hB : Continuous B) (hu : 0 < u.re) :
    Integrable f := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1 ×ˢ Icc (-π) π) hB.continuousOn
  let w := ComplexRankOneMoments.monomial 0 0 (-u - 1)
  have hw : Integrable w := ComplexRankOneMoments.integrable_monomial 0 0 (by
    simp
    linarith)
  have hwC := (hw.mul_const (C : ℂ)).hasFiniteIntegral
  rw [hasFiniteIntegral_iff_enorm, ← Complex.lintegral_comp_polarCoord_symm] at hwC
  refine ⟨hf, ?_⟩
  rw [hasFiniteIntegral_iff_enorm, ← Complex.lintegral_comp_polarCoord_symm]
  refine lt_of_le_of_lt (setLIntegral_mono' Complex.polarCoord.open_target.measurableSet ?_) hwC
  rintro ⟨s, θ⟩ ⟨hs, hθ⟩
  have ht : radialParameter s ∈ Icc (0 : ℝ) 1 := by
    refine ⟨(radialParameter_pos s).le, inv_le_one_of_one_le₀ ?_⟩
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (x := 1) (by linarith [sq_nonneg s])
  gcongr
  rw [enorm_le_iff_norm_le, h s hs θ hθ, norm_smul, norm_mul]
  have hn : ‖Complex.polarCoord.symm (s, θ)‖ = s :=
    (Complex.norm_polarCoord_symm (s, θ)).trans (abs_of_pos hs)
  simp only [w, ComplexRankOneMoments.monomial, pow_zero, one_mul, hn,
    Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left
    ((hC (radialParameter s, θ) ⟨ht, Ioo_subset_Icc_self hθ⟩).trans (le_abs_self C))
    (norm_nonneg _)

theorem HasPolarAmplitude.integrable {f : ℂ → E} {B : ℝ × ℝ → E} {u : ℂ}
    (h : HasPolarAmplitude f B u) (hf : Continuous f) (hB : Continuous B) (hu : 0 < u.re) :
    Integrable f :=
  h.integrable_of_aestronglyMeasurable hf.aestronglyMeasurable hB hu

/-- Polar coordinates and Fubini identify an integrable kernel with the Mellin
transform of its angular average at `2 * u`. -/
theorem HasPolarAmplitude.integral_eq_mellin_of_chart_measurable
    {f : ℂ → E} {B : ℝ × ℝ → E} {u : ℂ}
    (h : HasPolarAmplitude f B u)
    (hf : AEStronglyMeasurable (fun p : ℝ × ℝ => p.1 • f (Complex.polarCoord.symm p))
      (volume.restrict Complex.polarCoord.target)) (hi : Integrable f) :
    (∫ z, f z) = mellin ((Ioc 0 1).indicator (polarAmplitudeAverage B)) (2 * u) := by
  have hp : IntegrableOn (fun p : ℝ × ℝ => p.1 • f (Complex.polarCoord.symm p))
      Complex.polarCoord.target := by
    refine ⟨hf, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    calc
      _ = ∫⁻ p in Complex.polarCoord.target, ENNReal.ofReal p.1 • ‖f (Complex.polarCoord.symm p)‖ₑ := by
        apply setLIntegral_congr_fun Complex.polarCoord.open_target.measurableSet
        intro p hp
        have hs : 0 < p.1 := hp.1
        simp only [enorm_smul, ← ofReal_norm p.1, Real.norm_of_nonneg hs.le, smul_eq_mul]
      _ = ∫⁻ z : ℂ, ‖f z‖ₑ := Complex.lintegral_comp_polarCoord_symm (fun z => ‖f z‖ₑ)
      _ < ⊤ := hi.hasFiniteIntegral
  rw [← Complex.integral_comp_polarCoord_symm f, polarCoord_target, Measure.volume_eq_prod]
  rw [setIntegral_prod _ (by simpa only [Complex.polarCoord_target, Measure.volume_eq_prod] using hp),
    ← radialIntegral_eq_mellin]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  change (∫ θ in Ioo (-π) π, s • f (Complex.polarCoord.symm (s, θ))) =
    s • (((1 + s ^ 2 : ℝ) : ℂ) ^ (-u - 1) • polarAmplitudeAverage B (radialParameter s))
  rw [polarAmplitudeAverage, ← integral_smul, ← integral_smul]
  exact setIntegral_congr_fun measurableSet_Ioo (fun θ hθ => congrArg (s • ·) (h s hs θ hθ))

theorem HasPolarAmplitude.integral_eq_mellin {f : ℂ → E} {B : ℝ × ℝ → E} {u : ℂ}
    (h : HasPolarAmplitude f B u) (hf : Continuous f) (hi : Integrable f) :
    (∫ z, f z) = mellin ((Ioc 0 1).indicator (polarAmplitudeAverage B)) (2 * u) :=
  h.integral_eq_mellin_of_chart_measurable
    (continuous_fst.smul (hf.comp continuous_complexPolarCoord_symm)).aestronglyMeasurable hi

/-- Continuity of the polar amplitude suffices for the change of variables
when the kernel is integrable and may have a jump across the cut. -/
theorem HasPolarAmplitude.integral_eq_mellin_of_continuous_amplitude
    {f : ℂ → E} {B : ℝ × ℝ → E} {u : ℂ}
    (h : HasPolarAmplitude f B u) (hB : Continuous B) (hi : Integrable f) :
    (∫ z, f z) = mellin ((Ioc 0 1).indicator (polarAmplitudeAverage B)) (2 * u) := by
  let g (p : ℝ × ℝ) : E :=
    p.1 • (((1 + p.1 ^ 2 : ℝ) : ℂ) ^ (-u - 1) • B (radialParameter p.1, p.2))
  have hr : Continuous (fun p : ℝ × ℝ => radialParameter p.1) :=
    (Real.continuous_sqrt.comp (continuous_const.add (continuous_fst.pow 2))).inv₀
      (fun p => (Real.sqrt_pos.2 (by positivity : 0 < 1 + p.1 ^ 2)).ne')
  have hw : Continuous (fun p : ℝ × ℝ => ((1 + p.1 ^ 2 : ℝ) : ℂ) ^ (-u - 1)) :=
    (Complex.continuous_ofReal.comp (continuous_const.add (continuous_fst.pow 2))).cpow
      continuous_const (fun p =>
        Complex.ofReal_mem_slitPlane.mpr (by positivity : 0 < 1 + p.1 ^ 2))
  have hg : Continuous g := continuous_fst.smul (hw.smul (hB.comp (hr.prodMk continuous_snd)))
  apply h.integral_eq_mellin_of_chart_measurable _ hi
  apply hg.aestronglyMeasurable.congr
  refine (ae_restrict_iff' Complex.polarCoord.open_target.measurableSet).mpr
    (ae_of_all _ fun p hp => ?_)
  exact congrArg (p.1 • ·) (h p.1 hp.1 p.2 hp.2).symm

private theorem polarAmplitudeAverage_eq_intervalIntegral (B : ℝ × ℝ → E) :
    polarAmplitudeAverage B = fun t => ∫ θ in -π..π, B (t, θ) := by
  funext t
  rw [polarAmplitudeAverage, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    restrict_Ioo_eq_restrict_Icc, integral_Icc_eq_integral_Ioc]

theorem continuous_polarAmplitudeAverage {B : ℝ × ℝ → E} (hB : Continuous B) :
    Continuous (polarAmplitudeAverage B) := by
  have he : polarAmplitudeAverage B = fun t => ∫ θ in Icc (-π) π, B (t, θ) := by
    funext t
    rw [polarAmplitudeAverage, restrict_Ioo_eq_restrict_Icc]
  rw [he]
  exact continuous_parametric_integral_of_continuous (f := fun t θ => B (t, θ)) hB isCompact_Icc

/-- Angular averaging preserves smoothness in the open radial strip. -/
theorem contDiffOn_polarAmplitudeAverage {B : ℝ × ℝ → E}
    (hB : ContDiffOn ℝ ∞ B (Ioo (-1 : ℝ) 1 ×ˢ (univ : Set ℝ))) :
    ContDiffOn ℝ ∞ (polarAmplitudeAverage B) (Ioo (-1 : ℝ) 1) := by
  rw [polarAmplitudeAverage_eq_intervalIntegral]
  exact (contDiffOn_intervalIntegral_with_fderiv isOpen_Ioo isOpen_univ
    (by linarith [Real.pi_pos]) (subset_univ _) hB).1

/-- Every radial derivative of the angular average is the average of that derivative. -/
theorem iteratedDeriv_polarAmplitudeAverage {B : ℝ × ℝ → E}
    (hB : ContDiffOn ℝ ∞ B (Ioo (-1 : ℝ) 1 ×ˢ (univ : Set ℝ))) (m : ℕ)
    {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    iteratedDeriv m (polarAmplitudeAverage B) t =
      polarAmplitudeAverage (fun p => iteratedDeriv m (fun x => B (x, p.2)) p.1) t := by
  let U := Ioo (-1 : ℝ) 1
  have hU : IsOpen U := isOpen_Ioo
  have hab : -π ≤ π := by linarith [Real.pi_pos]
  rw [polarAmplitudeAverage_eq_intervalIntegral, polarAmplitudeAverage_eq_intervalIntegral]
  induction m generalizing B with
  | zero => simp
  | succ m ih =>
    let D (p : ℝ × ℝ) := fderiv ℝ B p (1, 0)
    have hOpen : IsOpen (U ×ˢ (univ : Set ℝ)) := hU.prod isOpen_univ
    have hD : ContDiffOn ℝ ∞ D (U ×ˢ univ) :=
      ((contDiffOn_infty_iff_fderiv_of_isOpen hOpen).mp hB).2.clm_apply contDiffOn_const
    have hslice (θ : ℝ) : EqOn (deriv (fun x => B (x, θ))) (fun x => D (x, θ)) U := by
      intro x hx
      have hp : (x, θ) ∈ U ×ˢ (univ : Set ℝ) := ⟨hx, mem_univ θ⟩
      have hd := (hB.contDiffAt (hOpen.mem_nhds hp)).differentiableAt (by simp)
      exact (hd.hasFDerivAt.comp_hasDerivAt x
        ((hasDerivAt_id x).prodMk (hasDerivAt_const x θ))).deriv
    have hI := (contDiffOn_intervalIntegral_with_fderiv hU isOpen_univ hab
      (subset_univ _) hB).2
    have hderiv : EqOn (deriv (fun x => ∫ θ in -π..π, B (x, θ)))
        (fun x => ∫ θ in -π..π, D (x, θ)) U := by
      intro x hx
      rw [← fderiv_apply_one_eq_deriv, hI x hx]
      apply intervalIntegral.integral_congr
      intro θ _
      exact (fderiv_apply_one_eq_deriv (f := fun x => B (x, θ)) (x := x)).trans (hslice θ hx)
    have hcongr {f g : ℝ → E} (h : EqOn f g U) :
        iteratedDeriv m f t = iteratedDeriv m g t := by
      rw [← iteratedDerivWithin_of_isOpen hU ht, ← iteratedDerivWithin_of_isOpen hU ht]
      exact iteratedDerivWithin_congr h ht
    simp only [iteratedDeriv_succ']
    rw [hcongr hderiv, ih hD]
    exact intervalIntegral.integral_congr fun θ _ => (hcongr (hslice θ)).symm

private theorem halfInterval_subset_openStrip : Icc (0 : ℝ) (1 / 2) ⊆ Ioo (-1) 1 :=
  fun _ ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- The endpoint numerator of the Mellin transform of a polar amplitude at `2 * u`. -/
def polarAmplitudeNumerator (n : ℕ) (B : ℝ × ℝ → E) (u : ℂ) : E :=
  endpointNumerator n (polarAmplitudeAverage B) (2 * u)

theorem differentiableOn_polarAmplitudeNumerator (n : ℕ) {B : ℝ × ℝ → E}
    (hB : Continuous B) (hSmooth : ContDiffOn ℝ ∞ B (Ioo (-1 : ℝ) 1 ×ˢ (univ : Set ℝ))) :
    DifferentiableOn ℂ (polarAmplitudeNumerator n B) {u | -((n + 1 : ℕ) : ℝ) < (2 * u).re} := by
  have hs := (contDiffOn_polarAmplitudeAverage hSmooth).mono halfInterval_subset_openStrip
  have h := Langlands.TruncatedMellin.differentiableOn_endpointNumerator n
    (hs.of_le (by simp)) (continuous_polarAmplitudeAverage hB).continuousOn
  exact h.comp (by fun_prop) (fun _ hu => hu)

/-- The endpoint numerator agrees with the cleared kernel integral on `Re(u) > 0`. -/
theorem HasPolarAmplitude.numerator_eq_smul_integral [CompleteSpace E] (n : ℕ)
    {f : ℂ → E} {B : ℝ × ℝ → E} {u : ℂ} (h : HasPolarAmplitude f B u)
    (hf : Continuous f) (hB : Continuous B)
    (hSmooth : ContDiffOn ℝ ∞ B (Ioo (-1 : ℝ) 1 ×ˢ (univ : Set ℝ))) (hu : 0 < u.re) :
    polarAmplitudeNumerator n B u = denominator (n + 1) (2 * u) • (∫ z, f z) := by
  have hs := (contDiffOn_polarAmplitudeAverage hSmooth).mono halfInterval_subset_openStrip
  rw [polarAmplitudeNumerator, h.integral_eq_mellin hf (h.integrable hf hB hu)]
  exact Langlands.TruncatedMellin.endpointNumerator_eq_smul_mellin n (hs.of_le (by simp))
    (continuous_polarAmplitudeAverage hB).continuousOn (by simpa using hu)

/-- Bounds for the amplitude and its radial derivatives give a uniform numerator bound
on each compact subset of the continuation half-plane. -/
theorem norm_polarAmplitudeNumerator_le_on_compact (n : ℕ) {S : Set ℂ} (hS : IsCompact S)
    (hhalf : S ⊆ {u | -((n + 1 : ℕ) : ℝ) < (2 * u).re}) :
    ∃ M : ℝ, ∀ (B : ℝ × ℝ → E) (C : ℝ),
      ContDiffOn ℝ ∞ B (Ioo (-1 : ℝ) 1 ×ˢ (univ : Set ℝ)) →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ θ ∈ Icc (-π) π, ‖B (t, θ)‖ ≤ C) →
      (∀ j ≤ n + 1, ∀ t ∈ Icc (0 : ℝ) (1 / 2), ∀ θ ∈ Icc (-π) π,
        ‖iteratedDeriv j (fun x => B (x, θ)) t‖ ≤ C) →
      ∀ u ∈ S, ‖polarAmplitudeNumerator n B u‖ ≤ M * C := by
  have hc : Continuous (fun u : ℂ => 2 * u) := by fun_prop
  obtain ⟨M, hM⟩ := Langlands.TruncatedMellin.norm_endpointNumerator_le_on_compact (E := E)
    n (hS.image hc) (by rintro _ ⟨u, hu, rfl⟩; exact hhalf hu)
  refine ⟨M * (2 * π), fun B C hSmooth h₀ hB u hu => ?_⟩
  have hSmoothAvg := contDiffOn_polarAmplitudeAverage hSmooth
  have hab : -π ≤ π := by linarith [Real.pi_pos]
  have hbound {A : ℝ × ℝ → E} {t : ℝ} (ht : ∀ θ ∈ Icc (-π) π, ‖A (t, θ)‖ ≤ C) :
      ‖polarAmplitudeAverage A t‖ ≤ (2 * π) * C := by
    rw [polarAmplitudeAverage, restrict_Ioo_eq_restrict_Icc]
    calc
      _ ≤ C * volume.real (Icc (-π) π) := norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top ht
      _ = _ := by rw [Real.volume_real_Icc_of_le hab]; ring
  rw [polarAmplitudeNumerator, mul_assoc]
  apply hM _ _ ((hSmoothAvg.mono halfInterval_subset_openStrip).of_le (by simp))
    _ _ _ (mem_image_of_mem _ hu)
  · intro t ht
    exact hbound (h₀ t ht)
  · intro j hj t ht
    have ht' := halfInterval_subset_openStrip ht
    have hs : ContDiffAt ℝ j (polarAmplitudeAverage B) t :=
      (hSmoothAvg.contDiffAt (isOpen_Ioo.mem_nhds ht')).of_le (by simp)
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num)) hs ht,
      iteratedDeriv_polarAmplitudeAverage hSmooth j ht']
    exact hbound (hB j hj t ht)

end Langlands.NormalizedIntertwining.Archimedean.ComplexRankOne
