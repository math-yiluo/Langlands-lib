import Langlands.Analysis.GaussianTaylorSchwartz
import Langlands.Analysis.SchwartzScaledCutoff

/-! # Density of polynomial Gaussians in Schwartz space -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform SchwartzMap

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Analysis.GaussianTaylorSchwartz

open PolynomialGaussianFourier (gaussian gaussianSchwartz gaussianSchwartz_apply)

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

private theorem fourier_derivative_bound (f : 𝓢(V, ℂ)) (hf : HasCompactSupport (f : V → ℂ)) :
    ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧
      ∀ (n : ℕ) (x : V), ‖iteratedFDeriv ℝ n ((𝓕 f : 𝓢(V, ℂ)) : V → ℂ) x‖ ≤ C * A ^ n := by
  obtain ⟨R, hR, hSupport⟩ := hf.isCompact.isBounded.subset_closedBall_lt 0 (0 : V)
  let C : ℝ := ∫ y : V, ‖f y‖
  let A : ℝ := 2 * Real.pi * ‖innerSL ℝ (E := V)‖ * R
  have hC : 0 ≤ C := integral_nonneg fun _ => norm_nonneg _
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  refine ⟨C, A, hC, hA, fun n x => ?_⟩
  rw [SchwartzMap.fourier_coe,
    Real.iteratedFDeriv_fourier (N := ⊤) (fun k _ => f.integrable_pow_mul volume k)
      (f.integrable.aestronglyMeasurable) (by exact le_top)]
  let I := fun y => VectorFourier.fourierPowSMulRight (innerSL ℝ) (f : V → ℂ) y n
  have hNorm (y : V) : ‖I y‖ ≤ A ^ n * ‖f y‖ := by
    refine (VectorFourier.norm_fourierPowSMulRight_le (innerSL ℝ) f y n).trans ?_
    by_cases hy : f y = 0
    · simp only [hy, norm_zero, mul_zero, le_rfl]
    · have hDist : ‖y‖ ≤ R := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using
          hSupport (subset_tsupport _ hy)
      rw [← mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left hDist (by positivity)) n) (norm_nonneg _)
  change ‖𝓕 I x‖ ≤ _
  calc
    _ ≤ ∫ y, ‖I y‖ := Real.norm_fourier_le_integral_norm I x
    _ ≤ ∫ y : V, A ^ n * ‖f y‖ := integral_mono_of_nonneg
      (Eventually.of_forall fun _ => norm_nonneg _)
      (f.integrable.norm.const_mul _) (Eventually.of_forall hNorm)
    _ = _ := by rw [integral_const_mul, mul_comm]

/-- Polynomial multiples of any fixed positive-scale Gaussian are dense for the full
Schwartz topology in real Euclidean coordinates. -/
def PolynomialGaussianDenseStatement : Prop :=
  ∀ (d : ℕ) (b : ℝ), 0 < b →
    Dense {Φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) | IsPolynomialGaussian b Φ}

theorem polynomialGaussianDense : PolynomialGaussianDenseStatement := by
  intro dim b hb
  let Euc := EuclideanSpace ℝ (Fin dim)
  let G : 𝓢(Euc, ℂ) := gaussianSchwartz b hb
  let M : 𝓢(Euc, ℂ) →L[ℂ] 𝓢(Euc, ℂ) := SchwartzMap.smulLeftCLM ℂ (G : Euc → ℂ)
  have hM (f : 𝓢(Euc, ℂ)) (x : Euc) : M f x = G x * f x :=
    SchwartzMap.smulLeftCLM_apply_apply G.hasTemperateGrowth f x
  let F : 𝓢(Euc, ℂ) ≃L[ℂ] 𝓢(Euc, ℂ) := FourierTransform.fourierCLE ℂ 𝓢(Euc, ℂ)
  let S := {f : 𝓢(Euc, ℂ) | HasCompactSupport (f : Euc → ℂ)}
  let K := closure {Φ : 𝓢(Euc, ℂ) | IsPolynomialGaussian b Φ}
  have hS : Dense S := dense_hasCompactSupport_schwartz
  have hFourier : Dense (F '' S) := F.surjective.denseRange.dense_image F.continuous hS
  have hPreimage : F '' S ⊆ M ⁻¹' K := by
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨C, A, hC, hA, hBound⟩ := fourier_derivative_bound f hf
    obtain ⟨Φ, hΦ, hVal⟩ := gaussianTaylorSchwartz dim b hb (F f)
      ((F f).smooth ⊤) C A hC hA hBound
    have hEq : M (F f) = Φ := by
      ext x
      rw [hM, hVal, show G x = gaussian b x from gaussianSchwartz_apply b hb x, mul_comm]
    change M (F f) ∈ K
    rw [hEq]
    exact hΦ
  have hImage (f : 𝓢(Euc, ℂ)) : M f ∈ K :=
    closure_minimal hPreimage (isClosed_closure.preimage M.continuous) (hFourier f)
  suffices S ⊆ K from (hS.mono this).of_closure
  intro f hf
  let h : Euc → ℂ := fun x => (Real.exp (b * ‖x‖ ^ 2) : ℂ)
  have hSmooth : ContDiff ℝ ∞ h := Complex.ofRealCLM.contDiff.comp
    (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_norm_sq ℝ)))
  let g : 𝓢(Euc, ℂ) := (hf.mul_right (f' := h)).toSchwartzMap ((f.smooth ⊤).mul hSmooth)
  have hEq : M g = f := by
    ext x
    rw [hM, show G x = gaussian b x from gaussianSchwartz_apply b hb x]
    change gaussian b x * (f x * (Real.exp (b * ‖x‖ ^ 2) : ℂ)) = _
    rw [gaussian, mul_left_comm, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, Complex.ofReal_one, mul_one]
  exact hEq ▸ hImage g

end Langlands.Analysis.GaussianTaylorSchwartz
