import Langlands.Analysis.SeveralComplex.ParametricIntegral
import Langlands.Analysis.SchwartzCompactFamilies
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Inversion

/-! # The Fourier–Laplace transform of a compact height profile -/

noncomputable section

open MeasureTheory Set SchwartzMap
open scoped ComplexInnerProductSpace FourierTransform SchwartzMap

set_option autoImplicit false

namespace Langlands.Analysis

variable {n : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin n)

private def heightLaplaceKernel (f : V → ℂ) (z : Fin n → ℂ) (x : V) : ℂ :=
  Complex.exp (-∑ j, z j * (x j : ℂ)) * f x

/-- The Fourier–Laplace transform with negative phase, in real height
coordinates. -/
def compactHeightLaplace (f : V → ℂ) (z : Fin n → ℂ) : ℂ :=
  ∫ x, heightLaplaceKernel f z x

/-- Frequency coordinates for the contour through `σ`, with the `2π`
factor of the real Fourier transform. -/
def shiftedHeightParameter (σ t : V) (j : Fin n) : ℂ :=
  (σ j : ℂ) + ((2 * Real.pi * t j : ℝ) : ℂ) * Complex.I

/-- The transform of a continuous compactly supported profile is entire in
the complex height parameters. -/
theorem differentiable_compactHeightLaplace {f : V → ℂ}
    (hf : Continuous f) (hS : HasCompactSupport f) :
    Differentiable ℂ (compactHeightLaplace f) := by
  let S := tsupport f
  let μ : Measure V := volume.restrict S
  have hSm : MeasurableSet S := (isClosed_tsupport f).measurableSet
  let : IsFiniteMeasure μ := ⟨by
    change (volume.restrict S) univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact hS.measure_lt_top⟩
  have hcont : Continuous fun p : (Fin n → ℂ) × V => heightLaplaceKernel f p.1 p.2 := by
    unfold heightLaplaceKernel
    refine (Complex.continuous_exp.comp (continuous_finsetSum _ fun i _ => ?_).neg).mul
      (hf.comp continuous_snd)
    exact ((continuous_apply i).comp continuous_fst).mul
      (Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).comp
        continuous_snd))
  have hdiff (x : V) : Differentiable ℂ (fun z => heightLaplaceKernel f z x) := by
    unfold heightLaplaceKernel
    exact (Complex.differentiable_exp.comp (Differentiable.fun_sum fun j _ =>
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).differentiable.mul_const
        (x j : ℂ))).neg).mul_const (f x)
  have hEq : compactHeightLaplace f = fun z => ∫ x, heightLaplaceKernel f z x ∂μ := by
    funext z
    unfold compactHeightLaplace μ
    rw [← integral_indicator hSm]
    apply integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
    · have hfx : f x = 0 := by
        by_contra hn
        exact hx (subset_closure (show x ∈ Function.support f from hn))
      simp [indicator_of_notMem hx, heightLaplaceKernel, hfx]
  rw [hEq, ← differentiableOn_univ]
  refine SeveralComplex.differentiableOn_integral_of_bounded μ (heightLaplaceKernel f)
    isOpen_univ (fun x => (hdiff x).differentiableOn)
    (fun z _ => (hcont.comp (continuous_const.prodMk continuous_id)).measurable.aestronglyMeasurable) ?_
  intro K _ hK
  obtain ⟨C, hC⟩ := (hK.prod hS).bddAbove_image hcont.norm.continuousOn
  refine ⟨max C 0, fun z hz x => ?_⟩
  by_cases hx : x ∈ S
  · exact (hC ⟨(z, x), ⟨hz, hx⟩, rfl⟩).trans (le_max_left _ _)
  · have hfx : f x = 0 := by
      by_contra hn
      exact hx (subset_closure (show x ∈ Function.support f from hn))
    simp [heightLaplaceKernel, hfx]

/-- Multiply a height profile by the negative exponential of the real
contour shift. -/
def heightWeightedProfile (f : V → ℂ) (σ : V) (x : V) : ℂ :=
  Complex.exp ((-inner ℝ σ x : ℝ) : ℂ) * f x

private theorem inner_eq_sum (x y : V) : inner ℝ x y = ∑ j, x j * y j := by
  simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]

/-- On a translated contour the transform is the usual Fourier transform of
the profile multiplied by the negative real height exponential. -/
theorem compactHeightLaplace_shifted_eq_fourier (f : V → ℂ) (σ t : V) :
    compactHeightLaplace f (shiftedHeightParameter σ t) = 𝓕 (heightWeightedProfile f σ) t := by
  rw [compactHeightLaplace, Real.fourier_eq']
  apply integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hsum : ∑ j, shiftedHeightParameter σ t j * (x j : ℂ) =
      (inner ℝ σ x : ℂ) + ((2 * Real.pi * inner ℝ x t : ℝ) : ℂ) * Complex.I := by
    calc
      _ = ∑ j, (((σ j * x j : ℝ) : ℂ) +
        ((2 * Real.pi * (x j * t j) : ℝ) : ℂ) * Complex.I) := by
        apply Finset.sum_congr rfl
        intro j _
        simp only [shiftedHeightParameter, Complex.ofReal_mul]
        ring
      _ = _ := by
        simp only [inner_eq_sum, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_add_distrib,
          Finset.mul_sum, Finset.sum_mul, mul_assoc]
  have he : -(∑ j, shiftedHeightParameter σ t j * (x j : ℂ)) =
      ((-2 * Real.pi * inner ℝ x t : ℝ) : ℂ) * Complex.I +
        ((-inner ℝ σ x : ℝ) : ℂ) := by
    rw [hsum]
    push_cast
    ring
  simp only [heightLaplaceKernel, he, Complex.exp_add, heightWeightedProfile, smul_eq_mul, mul_assoc]

/-- Fourier inversion on the contour through `σ` recovers the original
smooth compact height profile after multiplying by the positive real
height exponential. The spectral coefficient on this contour is
absolutely integrable. -/
theorem compactHeightLaplace_inversion {f : V → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hS : HasCompactSupport f) (σ : V) :
    Integrable (fun t => compactHeightLaplace f (shiftedHeightParameter σ t)) ∧
      ∀ x : V, Complex.exp (inner ℝ σ x : ℂ) *
        (∫ t : V, Complex.exp (((2 * Real.pi * inner ℝ t x : ℝ) : ℂ) * Complex.I) *
          compactHeightLaplace f (shiftedHeightParameter σ t)) = f x := by
  have hSmooth : ContDiff ℝ (⊤ : ℕ∞) (heightWeightedProfile f σ) := by
    unfold heightWeightedProfile
    exact (Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.comp
      ((innerSL ℝ σ).contDiff.neg))).mul hf
  have hSupport : HasCompactSupport (heightWeightedProfile f σ) := hS.mul_left
  let g := hSupport.toSchwartzMap hSmooth
  have h₀ : Integrable (heightWeightedProfile f σ) := g.integrable
  have h₁ : Integrable (𝓕 (heightWeightedProfile f σ)) := (𝓕 g).integrable
  simp_rw [compactHeightLaplace_shifted_eq_fourier]
  refine ⟨h₁, fun x => ?_⟩
  have hInv := h₀.fourierInv_fourier_eq h₁ (hSmooth.continuous.continuousAt (x := x))
  rw [Real.fourierInv_eq'] at hInv
  simp only [smul_eq_mul] at hInv
  rw [hInv]
  simp only [heightWeightedProfile, Complex.ofReal_neg, ← mul_assoc, ← Complex.exp_add,
    add_neg_cancel, Complex.exp_zero, one_mul]

/-- On a compact set of real contour shifts, every power of the frequency
norm times the absolute value of the coefficient is uniformly bounded. -/
theorem compactHeightLaplace_uniform_decay {f : V → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hS : HasCompactSupport f)
    {K : Set V} (hK : IsCompact K) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ ∈ K, ∀ t,
      (1 + ‖t‖) ^ N * ‖compactHeightLaplace f (shiftedHeightParameter σ t)‖ ≤ C := by
  have hSmooth : ContDiff ℝ (⊤ : ℕ∞) (fun p : V × V => heightWeightedProfile f p.1 p.2) :=
    (Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.comp
      (contDiff_inner (𝕜 := ℝ)).neg)).mul (hf.comp contDiff_snd)
  let g (σ : V) : 𝓢(V, ℂ) :=
    (hS.mul_left (f := fun x => Complex.exp ((-inner ℝ σ x : ℝ) : ℂ))).toSchwartzMap
      (hSmooth.comp (contDiff_const.prodMk contDiff_id))
  have hg (σ t : V) : g σ t = heightWeightedProfile f σ t := rfl
  have hcont : Continuous g := by
    refine SchwartzCompactFamilies.schwartzCompactFamilyContinuity V V ℂ g (tsupport f) hS ?_ ?_
    · intro σ t ht
      have hzero : f t = 0 := by
        by_contra hn
        exact ht (subset_closure (show t ∈ Function.support f from hn))
      simp [hg, heightWeightedProfile, hzero]
    · simpa only [hg] using hSmooth
  let B : 𝓢(V, ℂ) → ℝ := fun φ =>
    SchwartzMap.seminorm ℝ 0 0 φ + SchwartzMap.seminorm ℝ N 0 φ
  have hB : Continuous B :=
    ((schwartz_withSeminorms ℝ V ℂ).continuous_seminorm (0, 0)).add
      ((schwartz_withSeminorms ℝ V ℂ).continuous_seminorm (N, 0))
  have hBF : Continuous (fun σ => B (𝓕 (g σ))) :=
    hB.comp ((SchwartzMap.fourierTransformCLM ℂ).continuous.comp hcont)
  obtain ⟨C₀, hC₀⟩ := hK.bddAbove_image hBF.continuousOn
  refine ⟨2 ^ N * max C₀ 0, by positivity, fun σ hσ t => ?_⟩
  have hseminorm : B (𝓕 (g σ)) ≤ max C₀ 0 :=
    (hC₀ ⟨σ, hσ, rfl⟩).trans (le_max_left _ _)
  have hEq : compactHeightLaplace f (shiftedHeightParameter σ t) = (𝓕 (g σ)) t := by
    rw [compactHeightLaplace_shifted_eq_fourier, SchwartzMap.fourier_coe]
    rfl
  rw [hEq]
  have h1 := SchwartzMap.norm_le_seminorm ℝ (𝓕 (g σ)) t
  have hN := SchwartzMap.norm_pow_mul_le_seminorm ℝ (𝓕 (g σ)) N t
  have hsplit : 1 + ‖t‖ ≤ 2 * max 1 ‖t‖ := by
    linarith [le_max_left (1 : ℝ) ‖t‖, le_max_right (1 : ℝ) ‖t‖]
  calc
    _ ≤ (2 * max 1 ‖t‖) ^ N * ‖(𝓕 (g σ)) t‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hsplit _) (norm_nonneg _)
    _ = 2 ^ N * ((max 1 ‖t‖) ^ N * ‖(𝓕 (g σ)) t‖) := by rw [mul_pow, mul_assoc]
    _ ≤ 2 ^ N * B (𝓕 (g σ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rcases le_total ‖t‖ 1 with h | h
      · rw [max_eq_left h, one_pow, one_mul]
        have hN0 : 0 ≤ ‖t‖ ^ N * ‖(𝓕 (g σ)) t‖ := by positivity
        exact h1.trans (le_add_of_nonneg_right (hN0.trans hN))
      · rw [max_eq_right h]
        exact hN.trans (le_add_of_nonneg_left ((norm_nonneg _).trans h1))
    _ ≤ _ := mul_le_mul_of_nonneg_left hseminorm (by positivity)

end Langlands.Analysis
