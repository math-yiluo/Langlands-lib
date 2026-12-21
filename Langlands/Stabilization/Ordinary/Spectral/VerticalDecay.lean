import Langlands.Stabilization.Ordinary.Spectral.Laplace
import Langlands.Analysis.SchwartzCompactFamilies
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.InnerProductSpace.Dual

/-! # Uniform vertical decay and proper Levi restrictions -/

noncomputable section
set_option autoImplicit false

open MeasureTheory FourierTransform
open scoped ContDiff SchwartzMap Real RealInnerProductSpace FourierTransform

namespace Langlands.Stabilization.Ordinary.Spectral.Multiplier

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {f : V → ℂ}

/-- Imaginary shift in self-dual coordinates. -/
def twist (ξ : V) : V →L[ℝ] ℂ :=
  ((2 * π : ℝ) • innerSLFlip ℝ ξ).smulRight Complex.I

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem twist_apply (ξ v : V) :
    twist ξ v = (↑(2 * π * ⟪v, ξ⟫) : ℂ) * Complex.I := by
  simp only [twist, ContinuousLinearMap.smulRight_apply, smul_apply,
    smul_eq_mul, Complex.real_smul]
  rfl

/-- As the base parameter varies, the entire vertical restriction varies
continuously in the Schwartz topology. -/
theorem laplace_schwartz (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ g : (V →L[ℝ] ℂ) → 𝓢(V, ℂ), Continuous g ∧
      ∀ z ξ, laplace f (z + twist ξ) = g z ξ := by
  let H (z : V →L[ℝ] ℂ) (v : V) := Complex.exp (z v) * f v
  have hs : ContDiff ℝ ∞ (fun p : (V →L[ℝ] ℂ) × V => H p.1 p.2) :=
    (Complex.contDiff_exp.comp (contDiff_fst.clm_apply contDiff_snd)).mul (hf.comp contDiff_snd)
  let h (z : V →L[ℝ] ℂ) : 𝓢(V, ℂ) :=
    (hc.mul_left (f := fun v => Complex.exp (z v))).toSchwartzMap
      (hs.comp (contDiff_const.prodMk contDiff_id))
  have hh (z v) : h z v = H z v := rfl
  have hcont : Continuous h := by
    refine Langlands.Analysis.SchwartzCompactFamilies.schwartzCompactFamilyContinuity
      _ _ _ h (tsupport f) hc ?_ ?_
    · intro z v hv
      have hz : f v = 0 := by
        by_contra h'
        exact hv (subset_closure (show v ∈ Function.support f from h'))
      simp [hh, H, hz]
    · simpa only [hh] using hs
  refine ⟨fun z => 𝓕⁻ (h z), continuous_fourierInv.comp hcont, ?_⟩
  intro z ξ
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  unfold laplace
  apply integral_congr_ae
  filter_upwards with v
  simp only [add_apply, twist_apply, Complex.exp_add, hh, H]
  ring

/-- Restriction to the affine imaginary subspace coming from a Levi. -/
theorem laplace_restrict {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (u : Y →ₗᵢ[ℝ] V) (z : V →L[ℝ] ℂ) :
    ∃ β : 𝓢(Y, ℂ), ∀ y, β y = laplace f (z + twist (u y)) := by
  obtain ⟨g, _, hg⟩ := laplace_schwartz hf hc
  exact ⟨SchwartzMap.compCLMOfAntilipschitz (F := ℂ) ℝ (g := u.toContinuousLinearMap)
    (by fun_prop) u.isometry.antilipschitzWith (g z), fun y => (hg z (u y)).symm⟩

theorem laplace_uniform_decay (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    {K : Set (V →L[ℝ] ℂ)} (hK : IsCompact K) (n : ℕ) :
    ∃ C : ℝ, ∀ z ∈ K, ∀ ξ : V, ‖ξ‖ ^ n * ‖laplace f (z + twist ξ)‖ ≤ C := by
  obtain ⟨g, hg, he⟩ := laplace_schwartz hf hc
  have h : Continuous (fun z => SchwartzMap.seminorm ℝ n 0 (g z)) :=
    ((schwartz_withSeminorms ℝ V ℂ).continuous_seminorm (n, 0)).comp hg
  obtain ⟨C, hC⟩ := hK.bddAbove_image h.continuousOn
  refine ⟨C, fun z hz ξ => ?_⟩
  rw [he]
  exact (SchwartzMap.norm_pow_mul_le_seminorm ℝ (g z) n ξ).trans (hC ⟨z, hz, rfl⟩)

omit [MeasurableSpace V] [BorelSpace V] in
private theorem split_parameter (z : V →L[ℝ] ℂ) :
    ∃ ξ : V, z = Complex.ofRealCLM.comp (Complex.reCLM.comp z) + twist ξ ∧
      ‖Complex.imCLM.comp z‖ = 2 * π * ‖ξ‖ := by
  let y := (InnerProductSpace.toDual ℝ V).symm (Complex.imCLM.comp z)
  have hp : 0 < 2 * π := by positivity
  refine ⟨(2 * π)⁻¹ • y, ?_, ?_⟩
  · ext v : 1
    rw [add_apply, twist_apply, real_inner_comm, real_inner_smul_left,
      mul_inv_cancel_left₀ hp.ne']
    simp only [y, InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply,
      Complex.reCLM_apply, Complex.imCLM_apply, Complex.ofRealCLM_apply, Complex.re_add_im]
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), mul_inv_cancel_left₀ hp.ne']
    exact ((InnerProductSpace.toDual ℝ V).symm.norm_map _).symm

/-- Uniform tail in the norm of the imaginary part, without the Fourier
coordinate factor `2π` in the height. -/
theorem laplace_tail (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (r ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, ∀ z : V →L[ℝ] ℂ, ‖Complex.reCLM.comp z‖ ≤ r →
      R ≤ ‖Complex.imCLM.comp z‖ → ‖laplace f z‖ ≤ ε := by
  let ι : (V →L[ℝ] ℝ) → (V →L[ℝ] ℂ) := fun y => Complex.ofRealCLM.comp y
  have hi : Continuous ι := by unfold ι; fun_prop
  obtain ⟨C, hC⟩ := laplace_uniform_decay hf hc
    ((isCompact_closedBall (0 : V →L[ℝ] ℝ) r).image hi) 1
  refine ⟨2 * π * (max C 1 / ε), fun z hz hR => ?_⟩
  obtain ⟨ξ, he, hn⟩ := split_parameter z
  have hmem : Complex.reCLM.comp z ∈ Metric.closedBall (0 : V →L[ℝ] ℝ) r := by
    simpa using hz
  have h := hC _ ⟨_, hmem, rfl⟩ ξ
  change ‖ξ‖ ^ 1 * ‖laplace f (Complex.ofRealCLM.comp (Complex.reCLM.comp z) + twist ξ)‖ ≤ C at h
  rw [← he, pow_one] at h
  rw [hn] at hR
  have hξ : max C 1 / ε ≤ ‖ξ‖ := le_of_mul_le_mul_left hR (by positivity)
  have hξ' : 0 < ‖ξ‖ := lt_of_lt_of_le (by positivity) hξ
  exact le_of_mul_le_mul_left (h.trans ((le_max_left _ _).trans
    ((div_le_iff₀ hε).mp hξ))) hξ'

end Langlands.Stabilization.Ordinary.Spectral.Multiplier
