import Langlands.Analysis.ResolventWave
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Time averages of resolvent wave operators

Integrating the wave against a smooth compactly supported profile gives an
operator which factors through every power of the resolvent.
-/

noncomputable section

open Function MeasureTheory
open scoped ContDiff

set_option autoImplicit false

namespace Langlands.Analysis.ResolventWave

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem integrable_profile_smul {f : ℝ → ℂ} {g : ℝ → H}
    (hf : Continuous f) (hc : HasCompactSupport f) (hg : Continuous g) :
    Integrable (fun t => f t • g t) :=
  (hf.smul hg).integrable_of_hasCompactSupport hc.smul_right

variable [CompleteSpace H]
variable {S : H →L[ℂ] H} (hS : S.IsPositive)

/-- The vectorwise Bochner average of the wave against a continuous
compactly supported profile. -/
def average (h : DenseRange S) (b : ℝ) (f : ℝ → ℂ)
    (hf : Continuous f) (hc : HasCompactSupport f) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun v => ∫ t : ℝ, f t • wave hS b t v
      map_add' := by
        intro v w
        simp only [map_add, smul_add]
        exact integral_add
          (integrable_profile_smul hf hc (continuous_wave_apply hS h b v))
          (integrable_profile_smul hf hc (continuous_wave_apply hS h b w))
      map_smul' := by
        intro c v
        change (∫ t : ℝ, f t • wave hS b t (c • v)) = c • ∫ t : ℝ, f t • wave hS b t v
        simp_rw [map_smul, smul_comm (f _) c]
        exact integral_smul c _ }
    (∫ t : ℝ, ‖f t‖ * Real.cosh (|t| * Real.sqrt b)) fun v => by
      have hmajorant : Integrable (fun t : ℝ => ‖f t‖ * Real.cosh (|t| * Real.sqrt b)) :=
        (hf.norm.mul (Real.continuous_cosh.comp (continuous_abs.mul continuous_const)))
          |>.integrable_of_hasCompactSupport hc.norm.mul_right
      rw [← integral_mul_const]
      apply norm_integral_le_of_norm_le (hmajorant.mul_const ‖v‖)
      exact Filter.Eventually.of_forall fun t => by
        rw [norm_smul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (norm_wave_apply_le hS h b (le_refl |t|) v) (norm_nonneg _)

theorem average_apply (h : DenseRange S) (b : ℝ) {f : ℝ → ℂ}
    (hf : Continuous f) (hc : HasCompactSupport f) (v : H) :
    average hS h b f hf hc v = ∫ t : ℝ, f t • wave hS b t v :=
  rfl

theorem average_commute (h : DenseRange S) (b : ℝ) {f : ℝ → ℂ}
    (hf : Continuous f) (hc : HasCompactSupport f) {A : H →L[ℂ] H} (hA : Commute S A) :
    Commute (average hS h b f hf hc) A := by
  rw [commute_iff_eq]
  ext v
  change average hS h b f hf hc (A v) = A (average hS h b f hf hc v)
  rw [average_apply, average_apply,
    ← A.integral_comp_comm (integrable_profile_smul hf hc (continuous_wave_apply hS h b v))]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun t => by
    change f t • wave hS b t (A v) = A (f t • wave hS b t v)
    rw [map_smul]
    exact congrArg (fun w : H => f t • w) (DFunLike.congr_fun (wave_commute hS h hA b t).eq v)

/-- The differential operator \(b-\partial_t^2\) on the time profile. -/
def profileOperator (b : ℝ) (f : ℝ → ℂ) : ℝ → ℂ :=
  fun t => b • f t - deriv (deriv f) t

theorem contDiff_profileOperator (b : ℝ) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (profileOperator b f) :=
  (hf.const_smul b).sub (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hf).2).2

theorem tsupport_profileOperator_subset (b : ℝ) (f : ℝ → ℂ) :
    tsupport (profileOperator b f) ⊆ tsupport f := by
  apply closure_minimal _ isClosed_closure
  intro t ht
  by_contra htf
  have hf₀ : f t = 0 := notMem_support.mp fun hf => htf (subset_tsupport _ hf)
  have hdf₀ : deriv (deriv f) t = 0 :=
    deriv_of_notMem_tsupport fun hdf => htf (tsupport_deriv_subset hdf)
  exact ht (by simp [profileOperator, hf₀, hdf₀])

theorem hasCompactSupport_profileOperator (b : ℝ) {f : ℝ → ℂ} (hc : HasCompactSupport f) :
    HasCompactSupport (profileOperator b f) :=
  hc.mono' ((subset_tsupport _).trans (tsupport_profileOperator_subset b f))

omit [CompleteSpace H] in
private theorem integral_profile_smul_deriv {f : ℝ → ℂ} {g g' : ℝ → H}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hg : ∀ t, HasDerivAt g (g' t) t) (hg' : Continuous g') :
    (∫ t : ℝ, f t • g' t) = -∫ t : ℝ, deriv f t • g t := by
  have hg₀ : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  simpa only [ContinuousLinearMap.lsmul_apply] using
    integral_bilinear_hasDerivAt_right_eq_neg_left_of_integrable
      (L := ContinuousLinearMap.lsmul ℝ ℂ)
      (fun t _ => (hf.differentiable (by simp) t).hasDerivAt) (fun t _ => hg t)
      (integrable_profile_smul hf.continuous hc hg')
      (integrable_profile_smul (contDiff_infty_iff_deriv.mp hf).2.continuous hc.deriv hg₀)
      (integrable_profile_smul hf.continuous hc hg₀)

theorem average_eq_resolvent_mul (h : DenseRange S) (b : ℝ) {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    average hS h b f hf.continuous hc =
      S * average hS h b (profileOperator b f) (contDiff_profileOperator b hf).continuous
        (hasCompactSupport_profileOperator b hc) := by
  apply DFunLike.coe_injective
  have hSQ : DenseRange (fun v => (S ^ 2) v) := by
    simpa only [pow_two] using! h.comp h S.continuous
  apply (average hS h b f hf.continuous hc).continuous.ext_on hSQ
    (S * average hS h b (profileOperator b f) (contDiff_profileOperator b hf).continuous
      (hasCompactSupport_profileOperator b hc)).continuous
  rintro _ ⟨v, rfl⟩
  let d : ℝ → H := fun t => displacement hS b t v
  let e : ℝ → H := fun t => velocity hS b t v
  have hd (t : ℝ) : HasDerivAt d (e t) t :=
    ((ContinuousLinearMap.apply ℂ H v).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_displacement hS b t)
  have hSd : ∀ t, HasDerivAt (fun s => S (d s)) (S (e t)) t := fun t =>
    (S.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hd t)
  have hSe : ∀ t, HasDerivAt (fun s => S (e s)) ((b • S - 1) (d t)) t := by
    intro t
    have hv : S (acceleration hS b t v) = (b • S - 1) (d t) :=
      DFunLike.congr_fun (resolvent_mul_acceleration hS b t) v
    rw [← hv]
    exact (S.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_velocity_apply hS b t v)
  have hd₀ : Continuous d := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have he₀ : Continuous (fun t => S (e t)) :=
    continuous_iff_continuousAt.mpr fun t => (hSe t).continuousAt
  have hderiv := (contDiff_infty_iff_deriv.mp hf).2
  have hderiv₂ := (contDiff_infty_iff_deriv.mp hderiv).2
  have hi := integrable_profile_smul hf.continuous hc hd₀
  have hi₂ := integrable_profile_smul hderiv₂.continuous hc.deriv.deriv hd₀
  have hparts : (∫ t : ℝ, f t • (b • S - 1) (d t)) =
      ∫ t : ℝ, deriv (deriv f) t • S (d t) := by
    rw [integral_profile_smul_deriv hf hc hSe ((b • S - 1).continuous.comp hd₀),
      integral_profile_smul_deriv hderiv hc.deriv hSd he₀, neg_neg]
  have heq : (b • S - 1) (∫ t : ℝ, f t • d t) =
      S (∫ t : ℝ, deriv (deriv f) t • d t) := by
    rw [← (b • S - 1).integral_comp_comm hi, ← S.integral_comp_comm hi₂]
    simpa only [map_smul] using hparts
  have hprofile : (∫ t : ℝ, profileOperator b f t • d t) =
      b • (∫ t : ℝ, f t • d t) - (∫ t : ℝ, deriv (deriv f) t • d t) := by
    simpa only [profileOperator, sub_smul, smul_assoc, Pi.smul_apply, integral_smul] using
      integral_sub (hi.smul b) hi₂
  change average hS h b f hf.continuous hc ((S ^ 2) v) =
    S (average hS h b (profileOperator b f) (contDiff_profileOperator b hf).continuous
      (hasCompactSupport_profileOperator b hc) ((S ^ 2) v))
  simp only [average_apply, wave_apply_sq hS h]
  change (∫ t : ℝ, f t • d t) = S (∫ t : ℝ, profileOperator b f t • d t)
  rw [hprofile, map_sub, ContinuousLinearMap.map_smul_of_tower, ← heq, sub_apply, smul_apply]
  change (∫ t : ℝ, f t • d t) =
    b • S (∫ t : ℝ, f t • d t) - (b • S (∫ t : ℝ, f t • d t) - (∫ t : ℝ, f t • d t))
  abel

theorem average_factors_through_pow (h : DenseRange S) (b : ℝ) {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (n : ℕ) :
    ∃ B : H →L[ℂ] H, average hS h b f hf.continuous hc = S ^ n * B := by
  induction n generalizing f with
  | zero => exact ⟨average hS h b f hf.continuous hc, by simp⟩
  | succ n ih =>
    obtain ⟨B, hB⟩ := ih (contDiff_profileOperator b hf) (hasCompactSupport_profileOperator b hc)
    exact ⟨B, by rw [average_eq_resolvent_mul hS h b hf hc, hB, pow_succ', mul_assoc]⟩

end Langlands.Analysis.ResolventWave
