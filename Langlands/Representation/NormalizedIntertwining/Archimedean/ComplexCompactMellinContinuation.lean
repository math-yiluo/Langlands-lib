import Langlands.Analysis.Meromorphic.EndpointMellinNumerator
import Langlands.Analysis.SmoothIntervalIntegralOn
import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexCompactMellin

/-! # Continuation of the complex compact-chart integral -/

open MeasureTheory Set
open scoped Real ContDiff

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean.ComplexRankOne

open Langlands.Analysis (contDiffOn_intervalIntegral_with_fderiv)
open Langlands.Archimedean.ComplexUnitary (chartCompact swapRadial)
open Langlands.TruncatedMellin (denominator endpointNumerator)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem iteratedDeriv_intervalIntegral (m : ℕ) {U : Set ℝ} (hU : IsOpen U)
    {a b : ℝ} (hab : a ≤ b) {A : ℝ × ℝ → E}
    (hA : ContDiffOn ℝ ∞ A (U ×ˢ univ)) {t : ℝ} (ht : t ∈ U) :
    iteratedDeriv m (fun x => ∫ θ in a..b, A (x, θ)) t =
      ∫ θ in a..b, iteratedDeriv m (fun x => A (x, θ)) t := by
  induction m generalizing A with
  | zero => simp
  | succ m ih =>
    let D (p : ℝ × ℝ) := fderiv ℝ A p (1, 0)
    have hOpen : IsOpen (U ×ˢ (univ : Set ℝ)) := hU.prod isOpen_univ
    have hD : ContDiffOn ℝ ∞ D (U ×ˢ univ) :=
      ((contDiffOn_infty_iff_fderiv_of_isOpen hOpen).mp hA).2.clm_apply contDiffOn_const
    have hslice (θ : ℝ) : EqOn (deriv (fun x => A (x, θ))) (fun x => D (x, θ)) U := by
      intro x hx
      have hp : (x, θ) ∈ U ×ˢ (univ : Set ℝ) := ⟨hx, mem_univ θ⟩
      have h := (hA.contDiffAt (hOpen.mem_nhds hp)).differentiableAt
        (by simp)
      exact (h.hasFDerivAt.comp_hasDerivAt x
        ((hasDerivAt_id x).prodMk (hasDerivAt_const x θ))).deriv
    have hI := (contDiffOn_intervalIntegral_with_fderiv hU isOpen_univ hab
      (subset_univ _) hA).2
    have hderiv : EqOn (deriv (fun x => ∫ θ in a..b, A (x, θ)))
        (fun x => ∫ θ in a..b, D (x, θ)) U := by
      intro x hx
      rw [← fderiv_apply_one_eq_deriv, hI x hx]
      apply intervalIntegral.integral_congr
      intro θ _
      exact (fderiv_apply_one_eq_deriv (f := fun x => A (x, θ)) (x := x)).trans (hslice θ hx)
    have hcongr {f g : ℝ → E} (h : EqOn f g U) :
        iteratedDeriv m f t = iteratedDeriv m g t := by
      rw [← iteratedDerivWithin_of_isOpen hU ht, ← iteratedDerivWithin_of_isOpen hU ht]
      exact iteratedDerivWithin_congr h ht
    simp only [iteratedDeriv_succ']
    rw [hcongr hderiv, ih hD]
    exact intervalIntegral.integral_congr fun θ _ => (hcongr (hslice θ)).symm

private theorem angularAverage_eq_intervalIntegral
    (F : Matrix.unitaryGroup (Fin 2) ℂ → E) :
    angularAverage F = fun t => ∫ θ in -π..π, F (polarCompact (t, θ)) := by
  funext t
  rw [angularAverage, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    restrict_Ioo_eq_restrict_Icc, integral_Icc_eq_integral_Ioc]

theorem continuous_angularAverage (F : Matrix.unitaryGroup (Fin 2) ℂ → E)
    (hF : Continuous F) : Continuous (angularAverage F) := by
  have he : angularAverage F = fun t => ∫ θ in Icc (-π) π, F (polarCompact (t, θ)) := by
    funext t
    rw [angularAverage, restrict_Ioo_eq_restrict_Icc]
  rw [he]
  exact continuous_parametric_integral_of_continuous
    (f := fun t θ => F (polarCompact (t, θ))) (hF.comp continuous_polarCompact) isCompact_Icc

/-- A smooth pullback in the polar chart gives a smooth angular average on the open strip. -/
theorem contDiffOn_angularAverage {F : Matrix.unitaryGroup (Fin 2) ℂ → E}
    (hF : ContDiffOn ℝ ∞ (fun p => F (polarCompact p))
      (Ioo (-1 : ℝ) 1 ×ˢ (univ : Set ℝ))) :
    ContDiffOn ℝ ∞ (angularAverage F) (Ioo (-1 : ℝ) 1) := by
  rw [angularAverage_eq_intervalIntegral]
  exact (contDiffOn_intervalIntegral_with_fderiv isOpen_Ioo isOpen_univ
    (by linarith [Real.pi_pos]) (subset_univ _) hF).1

theorem iteratedDeriv_angularAverage {F : Matrix.unitaryGroup (Fin 2) ℂ → E}
    (hF : ContDiffOn ℝ ∞ (fun p => F (polarCompact p))
      (Ioo (-1 : ℝ) 1 ×ˢ (univ : Set ℝ))) (m : ℕ)
    {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    iteratedDeriv m (angularAverage F) t =
      ∫ θ in -π..π, iteratedDeriv m (fun x => F (polarCompact (x, θ))) t := by
  rw [angularAverage_eq_intervalIntegral]
  exact iteratedDeriv_intervalIntegral m isOpen_Ioo (by linarith [Real.pi_pos]) hF ht

private theorem halfInterval_subset_openStrip : Icc (0 : ℝ) (1 / 2) ⊆ Ioo (-1) 1 :=
  fun _ ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- The compact-chart integral after clearing the Mellin denominator in `2u`. -/
def compactNumerator (n : ℕ) (F : Matrix.unitaryGroup (Fin 2) ℂ → E) (u : ℂ) : E :=
  endpointNumerator n (angularAverage F) (2 * u)

theorem differentiableOn_compactNumerator (n : ℕ)
    {F : Matrix.unitaryGroup (Fin 2) ℂ → E} (hF : Continuous F)
    (hSmooth : ContDiffOn ℝ ∞ (fun p => F (polarCompact p))
      (Ioo (-1 : ℝ) 1 ×ˢ (univ : Set ℝ))) :
    DifferentiableOn ℂ (compactNumerator n F) {u | -((n + 1 : ℕ) : ℝ) < (2 * u).re} := by
  have hs := (contDiffOn_angularAverage hSmooth).mono halfInterval_subset_openStrip
  have h := Langlands.TruncatedMellin.differentiableOn_endpointNumerator n
    (hs.of_le (by simp)) (continuous_angularAverage F hF).continuousOn
  exact h.comp (by fun_prop) (fun _ hu => hu)

/-- The numerator agrees on `Re(u) > 0` with the cleared initial integral. -/
theorem compactNumerator_eq_smul_integral [CompleteSpace E] (n : ℕ)
    {F : Matrix.unitaryGroup (Fin 2) ℂ → E} (hF : Continuous F)
    (hSmooth : ContDiffOn ℝ ∞ (fun p => F (polarCompact p))
      (Ioo (-1 : ℝ) 1 ×ˢ (univ : Set ℝ))) {u : ℂ} (hu : 0 < u.re) :
    compactNumerator n F u =
      denominator (n + 1) (2 * u) • (∫ z, swapRadial u z • F (chartCompact z)) := by
  have hs := (contDiffOn_angularAverage hSmooth).mono halfInterval_subset_openStrip
  rw [compactNumerator, compactIntegral_eq_mellin F hF hu]
  exact Langlands.TruncatedMellin.endpointNumerator_eq_smul_mellin n (hs.of_le (by simp))
    (continuous_angularAverage F hF).continuousOn (by simpa using hu)

/-- A common bound for the polar pullback and its radial derivatives bounds the
numerator on each compact subset of its continuation half-plane. -/
theorem norm_compactNumerator_le_on_compact (n : ℕ) {S : Set ℂ} (hS : IsCompact S)
    (hhalf : S ⊆ {u | -((n + 1 : ℕ) : ℝ) < (2 * u).re}) :
    ∃ M : ℝ, ∀ (F : Matrix.unitaryGroup (Fin 2) ℂ → E) (B : ℝ),
      ContDiffOn ℝ ∞ (fun p => F (polarCompact p)) (Ioo (-1 : ℝ) 1 ×ˢ (univ : Set ℝ)) →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ θ ∈ Icc (-π) π, ‖F (polarCompact (t, θ))‖ ≤ B) →
      (∀ j ≤ n + 1, ∀ t ∈ Icc (0 : ℝ) (1 / 2), ∀ θ ∈ Icc (-π) π,
        ‖iteratedDeriv j (fun x => F (polarCompact (x, θ))) t‖ ≤ B) →
      ∀ u ∈ S, ‖compactNumerator n F u‖ ≤ M * B := by
  have hc : Continuous (fun u : ℂ => 2 * u) := by fun_prop
  obtain ⟨M, hM⟩ := Langlands.TruncatedMellin.norm_endpointNumerator_le_on_compact (E := E)
    n (hS.image hc) (by rintro _ ⟨u, hu, rfl⟩; exact hhalf hu)
  refine ⟨M * (2 * π), fun F B hSmooth h₀ hB u hu => ?_⟩
  have hSmoothAvg := contDiffOn_angularAverage hSmooth
  have hab : -π ≤ π := by linarith [Real.pi_pos]
  have hbound {f : ℝ → E} (hf : ∀ θ ∈ Icc (-π) π, ‖f θ‖ ≤ B) :
      ‖∫ θ in -π..π, f θ‖ ≤ (2 * π) * B := by
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
    calc
      _ ≤ B * volume.real (Icc (-π) π) := norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top hf
      _ = _ := by rw [Real.volume_real_Icc_of_le hab]; ring
  rw [compactNumerator, mul_assoc]
  apply hM _ _ ((hSmoothAvg.mono halfInterval_subset_openStrip).of_le (by simp))
    _ _ _ (mem_image_of_mem _ hu)
  · intro t ht
    rw [angularAverage_eq_intervalIntegral]
    exact hbound (h₀ t ht)
  · intro j hj t ht
    have ht' := halfInterval_subset_openStrip ht
    have hs : ContDiffAt ℝ j (angularAverage F) t :=
      (hSmoothAvg.contDiffAt (isOpen_Ioo.mem_nhds ht')).of_le (by simp)
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num)) hs ht,
      iteratedDeriv_angularAverage hSmooth j ht']
    exact hbound (hB j hj t ht)

end Langlands.NormalizedIntertwining.Archimedean.ComplexRankOne
