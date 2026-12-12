import Langlands.Analysis.ScalarWaveKernel
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Wave operators from a positive resolvent

For a positive bounded operator `S` with dense range, the continuous
functional calculus gives the wave with spectral coefficient `b - S⁻¹`.
The weighted scalar kernel acts first on the image of `S²`, and a bound
relative to `S²` extends the action to the Hilbert space.
-/

noncomputable section

open Function MeasureTheory
open scoped InnerProductSpace NNReal Topology

set_option autoImplicit false

namespace Langlands.Analysis.ResolventWave

private theorem hasDerivAt_of_eval {A : Type*} [TopologicalSpace A] [CompactSpace A]
    {f g : ℝ → C(A, ℝ)} (hg : Continuous g)
    (h : ∀ t a, HasDerivAt (fun x => f x a) (g t a) t) (t : ℝ) :
    HasDerivAt f (g t) t := by
  have heq : f = fun u => f t + ∫ z in t..u, g z := by
    funext u
    ext a
    let e : C(A, ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ a
    change f u a = f t a + e (∫ z in t..u, g z)
    rw [← e.intervalIntegral_comp_comm (hg.intervalIntegrable t u)]
    change f u a = f t a + ∫ z in t..u, g z a
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => h z a)
      ((e.continuous.comp hg).intervalIntegrable t u)]
    abel
  have hint := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable t t)
    hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  rw [heq]
  exact hint.const_add (f t)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {S : H →L[ℂ] H} (hS : ContinuousLinearMap.IsPositive (𝕜 := ℂ) (E := H) S)

private def spectralValue (x : spectrum ℝ S) : ℝ≥0 :=
  ⟨x, (SpectrumRestricts.nnreal_iff (a := S)).mp
    (ContinuousLinearMap.IsPositive.spectrumRestricts (f := S) hS) x x.property⟩

private theorem continuous_spectralValue : Continuous (spectralValue hS) :=
  continuous_subtype_val.subtype_mk _

private def spectralFamily (f : C(ℝ × ℝ≥0, ℝ)) : C(ℝ, C(spectrum ℝ S, ℝ)) :=
  (f.comp ⟨fun p : ℝ × spectrum ℝ S => (p.1, spectralValue hS p.2),
    continuous_fst.prodMk ((continuous_spectralValue hS).comp continuous_snd)⟩).curry

private def displacementMap (b : ℝ) : C(ℝ, C(spectrum ℝ S, ℝ)) :=
  spectralFamily hS ⟨_, ScalarWave.continuous_weightedKernel b⟩

private def velocityMap (b : ℝ) : C(ℝ, C(spectrum ℝ S, ℝ)) :=
  spectralFamily hS ⟨_, ScalarWave.continuous_weightedVelocity b⟩

private def accelerationMap (b : ℝ) : C(ℝ, C(spectrum ℝ S, ℝ)) :=
  spectralFamily hS ⟨_, ScalarWave.continuous_weightedAcceleration b⟩

/-- The displacement operator with the square of the resolvent as weight. -/
def displacement (b t : ℝ) : H →L[ℂ] H :=
  cfcHom (R := ℝ) (a := S) hS.isSelfAdjoint (displacementMap hS b t)

/-- The first time derivative of the weighted displacement. -/
def velocity (b t : ℝ) : H →L[ℂ] H :=
  cfcHom (R := ℝ) (a := S) hS.isSelfAdjoint (velocityMap hS b t)

/-- The second time derivative of the weighted displacement. -/
def acceleration (b t : ℝ) : H →L[ℂ] H :=
  cfcHom (R := ℝ) (a := S) hS.isSelfAdjoint (accelerationMap hS b t)

theorem hasDerivAt_displacement (b t : ℝ) :
    HasDerivAt (displacement hS b) (velocity hS b t) t :=
  (cfcL (R := ℝ) (a := S) hS.isSelfAdjoint).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_of_eval (velocityMap hS b).continuous
      (fun u x => ScalarWave.hasDerivAt_weightedKernel b u (spectralValue hS x)) t)

theorem hasDerivAt_velocity (b t : ℝ) :
    HasDerivAt (velocity hS b) (acceleration hS b t) t :=
  (cfcL (R := ℝ) (a := S) hS.isSelfAdjoint).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_of_eval (accelerationMap hS b).continuous
      (fun u x => ScalarWave.hasDerivAt_weightedVelocity b u (spectralValue hS x)) t)

private def coordinate : C(spectrum ℝ S, ℝ) :=
  (ContinuousMap.id ℝ).restrict (spectrum ℝ S)

private theorem norm_cfcHom_apply_le {f g : C(spectrum ℝ S, ℝ)}
    (h : ∀ x, |f x| ≤ |g x|) (v : H) :
    ‖cfcHom (R := ℝ) (a := S) hS.isSelfAdjoint f v‖ ≤
      ‖cfcHom (R := ℝ) (a := S) hS.isSelfAdjoint g v‖ := by
  have hfg : f * f ≤ g * g := fun x => by
    change f x * f x ≤ g x * g x
    simpa only [sq, abs_mul_abs_self] using (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr (h x)
  have hpos := ContinuousLinearMap.le_def.mp (cfcHom_mono (R := ℝ) (a := S) hS.isSelfAdjoint hfg)
  rw [map_mul, map_mul] at hpos
  have hinner := hpos.re_inner_nonneg_left v
  rw [sub_apply, inner_sub_left, map_sub, sub_nonneg] at hinner
  have hf := (cfcHom_predicate hS.isSelfAdjoint f).adjoint_eq
  have hg := (cfcHom_predicate hS.isSelfAdjoint g).adjoint_eq
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_left, hf,
    ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_left, hg]
  exact hinner

theorem norm_displacement_apply_le (b : ℝ) {t T : ℝ} (ht : |t| ≤ T) (v : H) :
    ‖displacement hS b t v‖ ≤ Real.cosh (T * Real.sqrt b) * ‖(S ^ 2) v‖ := by
  let c := Real.cosh (T * Real.sqrt b)
  have h := norm_cfcHom_apply_le hS (f := displacementMap hS b t)
    (g := c • coordinate ^ 2) (fun x => by
      change |ScalarWave.weightedKernel b t (spectralValue hS x)| ≤ |c * (x : ℝ) ^ 2|
      rw [abs_of_nonneg (mul_nonneg (Real.cosh_pos _).le (sq_nonneg _)), mul_comm]
      exact ScalarWave.abs_weightedKernel_le b ht (spectralValue hS x)) v
  have hc : 0 ≤ c := (Real.cosh_pos _).le
  have hcoord : cfcHom (R := ℝ) (a := S) hS.isSelfAdjoint coordinate = S := cfcHom_id _
  rw [map_smul, map_pow, hcoord] at h
  simpa only [displacement, smul_apply, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hc] using h

omit [CompleteSpace H] in
private theorem denseRange_sq (h : DenseRange S) : DenseRange ((S ^ 2 : H →L[ℂ] H) : H → H) := by
  rw [pow_two]
  exact h.comp h S.continuous

/-- The wave family obtained by extension from the image of the squared resolvent. -/
def wave (b t : ℝ) : H →L[ℂ] H :=
  (displacement hS b t).toLinearMap.extendOfNorm ((S ^ 2).toLinearMap)

theorem wave_apply_sq (h : DenseRange S) (b t : ℝ) (v : H) :
    wave hS b t ((S ^ 2) v) = displacement hS b t v :=
  LinearMap.extendOfNorm_eq (denseRange_sq h)
    ⟨_, norm_displacement_apply_le hS b (le_refl |t|)⟩ v

theorem norm_wave_apply_le (h : DenseRange S) (b : ℝ) {t T : ℝ} (ht : |t| ≤ T) (v : H) :
    ‖wave hS b t v‖ ≤ Real.cosh (T * Real.sqrt b) * ‖v‖ :=
  LinearMap.norm_extendOfNorm_apply_le (denseRange_sq h) _
    (norm_displacement_apply_le hS b ht) v

theorem wave_zero (h : DenseRange S) (b : ℝ) : wave hS b 0 = 1 := by
  have heq : displacementMap hS b 0 = coordinate ^ 2 := by
    ext x
    change (x : ℝ) ^ 2 * ScalarWave.kernel (ScalarWave.coefficient b (spectralValue hS x)) 0 = _
    simp [coordinate]
  have hdisp : displacement hS b 0 = S ^ 2 := by
    rw [displacement, heq, map_pow]
    exact congrArg (fun x : H →L[ℂ] H => x ^ 2) (cfcHom_id (R := ℝ) hS.isSelfAdjoint)
  apply DFunLike.coe_injective
  apply (wave hS b 0).continuous.ext_on (denseRange_sq h) (1 : H →L[ℂ] H).continuous
  rintro _ ⟨v, rfl⟩
  rw [wave_apply_sq hS h, hdisp]
  rfl

theorem velocity_zero (b : ℝ) : velocity hS b 0 = 0 := by
  have heq : velocityMap hS b 0 = 0 := by
    ext x
    change (x : ℝ) ^ 2 * ScalarWave.velocity (ScalarWave.coefficient b (spectralValue hS x)) 0 = 0
    simp
  rw [velocity, heq, map_zero]

theorem resolvent_mul_acceleration (b t : ℝ) :
    S * acceleration hS b t = (b • S - 1) * displacement hS b t := by
  have heq : coordinate * accelerationMap hS b t =
      (b • coordinate - 1) * displacementMap hS b t := by
    ext x
    change (x : ℝ) * ((x : ℝ) * (b * (x : ℝ) - 1) *
      ScalarWave.kernel (ScalarWave.coefficient b (spectralValue hS x)) t) =
      (b * (x : ℝ) - 1) * ((x : ℝ) ^ 2 *
        ScalarWave.kernel (ScalarWave.coefficient b (spectralValue hS x)) t)
    ring
  have h := congrArg (cfcHom (R := ℝ) (a := S) hS.isSelfAdjoint) heq
  simpa only [map_mul, map_sub, map_smul, map_one, coordinate, cfcHom_id,
    acceleration, displacement] using h

theorem wave_neg (b t : ℝ) : wave hS b (-t) = wave hS b t := by
  have heq : displacementMap hS b (-t) = displacementMap hS b t := by
    ext x
    change (x : ℝ) ^ 2 * ScalarWave.kernel (ScalarWave.coefficient b (spectralValue hS x)) (-t) =
      (x : ℝ) ^ 2 * ScalarWave.kernel (ScalarWave.coefficient b (spectralValue hS x)) t
    rw [ScalarWave.kernel_neg]
  simp only [wave, displacement, heq]

theorem hasDerivAt_wave_apply_sq (h : DenseRange S) (b t : ℝ) (v : H) :
    HasDerivAt (fun s => wave hS b s ((S ^ 2) v)) (velocity hS b t v) t := by
  simp_rw [wave_apply_sq hS h]
  exact ((ContinuousLinearMap.apply ℂ H v).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_displacement hS b t)

theorem hasDerivAt_velocity_apply (b t : ℝ) (v : H) :
    HasDerivAt (fun s => velocity hS b s v) (acceleration hS b t v) t :=
  ((ContinuousLinearMap.apply ℂ H v).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_velocity hS b t)

theorem continuous_wave_apply (h : DenseRange S) (b : ℝ) (v : H) :
    Continuous (fun t => wave hS b t v) := by
  refine continuous_iff_continuousAt.mpr fun t => Metric.continuousAt_iff.mpr fun ε hε => ?_
  let T := |t| + 1
  let C := Real.cosh (T * Real.sqrt b)
  have hC : 0 < C := Real.cosh_pos _
  have hbound {s : ℝ} (hs : |s| ≤ T) (x y : H) :
      dist (wave hS b s x) (wave hS b s y) ≤ C * dist x y := by
    simpa only [dist_eq_norm, map_sub] using norm_wave_apply_le hS h b hs (x - y)
  obtain ⟨_, ⟨w, rfl⟩, hw⟩ := Metric.mem_closure_iff.mp (denseRange_sq h v)
    (ε / (4 * C)) (by positivity)
  have hw' : C * dist v ((S ^ 2) w) < ε / 4 := by
    have hmul := (lt_div_iff₀ (show 0 < 4 * C by positivity)).mp hw
    nlinarith only [hmul]
  have hcont := (hasDerivAt_wave_apply_sq hS h b t w).continuousAt
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (by positivity)
  refine ⟨min δ 1, lt_min hδ zero_lt_one, ?_⟩
  intro s hs
  have hst : |s - t| < 1 := (Real.dist_eq s t) ▸ (lt_min_iff.mp hs).2
  have hsT : |s| ≤ T := by
    have ht' : |s| ≤ |s - t| + |t| := by
      simpa only [sub_add_cancel] using abs_add_le (s - t) t
    dsimp [T]
    linarith
  have htT : |t| ≤ T := le_add_of_nonneg_right zero_le_one
  have hsapprox := (hbound hsT v ((S ^ 2) w)).trans_lt hw'
  have htapprox := (hbound htT v ((S ^ 2) w)).trans_lt hw'
  have hmid := hclose (lt_min_iff.mp hs).1
  have htri := dist_triangle4 (wave hS b s v) (wave hS b s ((S ^ 2) w))
    (wave hS b t ((S ^ 2) w)) (wave hS b t v)
  rw [dist_comm (wave hS b t ((S ^ 2) w)) (wave hS b t v)] at htri
  linarith

theorem wave_commute (h : DenseRange S) {A : H →L[ℂ] H} (hA : Commute S A) (b t : ℝ) :
    Commute (wave hS b t) A := by
  have hdisp : Commute (displacement hS b t) A :=
    IsSelfAdjoint.commute_cfcHom (𝕜 := ℝ) hS.isSelfAdjoint hS.isSelfAdjoint hA _
  rw [commute_iff_eq]
  apply DFunLike.coe_injective
  apply (wave hS b t * A).continuous.ext_on (denseRange_sq h) (A * wave hS b t).continuous
  rintro _ ⟨v, rfl⟩
  have hv : (S ^ 2) (A v) = A ((S ^ 2) v) := DFunLike.congr_fun (hA.pow_left 2).eq v
  change wave hS b t (A ((S ^ 2) v)) = A (wave hS b t ((S ^ 2) v))
  rw [← hv, wave_apply_sq hS h, wave_apply_sq hS h]
  exact DFunLike.congr_fun hdisp.eq v

end Langlands.Analysis.ResolventWave
