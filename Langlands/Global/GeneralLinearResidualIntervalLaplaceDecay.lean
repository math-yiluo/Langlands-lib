import Langlands.Global.GeneralLinearResidualIntervalGramPlane
import Langlands.Analysis.CompactHeightLaplace

/-! # Uniform Laplace estimates on interval strips -/
noncomputable section
open Complex Langlands.Analysis MeasureTheory Set Submodule
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Langlands.Global.GeneralLinearResidual

variable {r n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)

/-- Complex extension of a real matrix acting on block exponents. -/
def blockHeightParameter (T : Fin r → Fin n → ℝ) (s : Fin r → ℂ) (j : Fin n) : ℂ :=
  ∑ i, s i * (T i j : ℂ)

theorem differentiable_blockHeightParameter (T : Fin r → Fin n → ℝ) :
    Differentiable ℂ (blockHeightParameter T) := by
  apply differentiable_pi.mpr
  intro j
  unfold blockHeightParameter
  fun_prop

namespace HeightIntervalChart
variable (C : HeightIntervalChart r) (T : Fin r → Fin n → ℝ)
local notation "E" => IntervalCentreEuclideanSpace C.m C.d
local notation "eC" => intervalCentreEuclideanEquiv C.m C.d C.hm

/-- Fourier frequency of the imaginary centre, in the height coordinates of `T`. -/
def planeFrequency : E →ₗ[ℝ] V where
  toFun v := WithLp.toLp 2 fun j => (∑ i, ((eC).symm v).val (C.slots i).1 * T i j) / (2 * Real.pi)
  map_add' v w := by ext; simp [add_mul, Finset.sum_add_distrib, add_div]
  map_smul' a v := by ext; simp [mul_assoc, ← Finset.mul_sum, mul_div_assoc]

def stripRealPart (x : C.Centre) (u : E) (a : ℝ) : V :=
  WithLp.toLp 2 fun j => (blockHeightParameter T (C.lineParameter x u 0 a) j).re

theorem blockHeightParameter_line (x : C.Centre) {u : E} (hu : ‖u‖ = 1)
    (w : (ℝ ∙ u)ᗮ) (ζ : ℂ) :
    blockHeightParameter T (C.lineParameter x u w ζ) =
      shiftedHeightParameter (C.stripRealPart T x u ζ.re)
        (C.planeFrequency T (unitLineCoordinates u hu (w, ζ.im))) := by
  funext j
  have hπ : 2 * Real.pi ≠ 0 := by positivity
  apply Complex.ext
  · simp [stripRealPart, shiftedHeightParameter, blockHeightParameter, lineParameter,
      intervalArray, intervalCentreLine]
  · simp [shiftedHeightParameter, blockHeightParameter, lineParameter, intervalArray,
      intervalCentreLine, planeFrequency, unitLineCoordinates_apply, mul_div_cancel₀ _ hπ]

/-- Uniform decay in the image frequency, including singular matrices. -/
theorem laplace_frequency_decay {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f)
    (x : C.Centre) {u : E} (hu : ‖u‖ = 1) (b a : ℝ) (p : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (w : (ℝ ∙ u)ᗮ) (ζ : ℂ), ζ.re ∈ Icc b a →
      (1 + ‖C.planeFrequency T (unitLineCoordinates u hu (w, ζ.im))‖) ^ p *
        ‖compactHeightLaplace f (blockHeightParameter T (C.lineParameter x u w ζ))‖ ≤ M := by
  have hcont : Continuous (C.stripRealPart T x u) := by
    unfold stripRealPart
    refine (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp
      (f := fun a : ℝ => fun j => (blockHeightParameter T (C.lineParameter x u 0 a) j).re) ?_
    apply continuous_pi
    intro j
    exact Complex.continuous_re.comp ((continuous_apply j).comp
      ((differentiable_blockHeightParameter T).continuous.comp
        ((C.differentiable_lineParameter x u 0).continuous.comp Complex.continuous_ofReal)))
  obtain ⟨M, hM, h⟩ := compactHeightLaplace_uniform_decay hf hs ((isCompact_Icc (a := b) (b := a)).image hcont) p
  refine ⟨M, hM, fun w ζ hζ => ?_⟩
  rw [C.blockHeightParameter_line T x hu]
  exact h _ ⟨ζ.re, hζ, rfl⟩ _

theorem laplace_strip_decay (hT : Function.Injective (C.planeFrequency T))
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f)
    (x : C.Centre) {u : E} (hu : ‖u‖ = 1) (b a : ℝ) (p : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (w : (ℝ ∙ u)ᗮ) (ζ : ℂ), ζ.re ∈ Icc b a →
      (1 + ‖unitLineCoordinates u hu (w, ζ.im)‖) ^ p *
        ‖compactHeightLaplace f (blockHeightParameter T (C.lineParameter x u w ζ))‖ ≤ M := by
  obtain ⟨L, hL⟩ := (C.planeFrequency T).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hT)
  let A := L.toContinuousLinearMap
  have hbound (v : E) : 1 + ‖v‖ ≤ (1 + ‖A‖) * (1 + ‖C.planeFrequency T v‖) := by
    have he : A (C.planeFrequency T v) = v := DFunLike.congr_fun hL v
    have hh := A.le_opNorm (C.planeFrequency T v)
    rw [he] at hh
    nlinarith [norm_nonneg A, norm_nonneg (C.planeFrequency T v)]
  obtain ⟨M, hM, h⟩ := C.laplace_frequency_decay T hf hs x hu b a p
  refine ⟨(1 + ‖A‖) ^ p * M, by positivity, fun w ζ hζ => ?_⟩
  apply le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (hbound (unitLineCoordinates u hu (w, ζ.im))) p) (norm_nonneg _))
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h w ζ hζ) (by positivity)

end HeightIntervalChart
end Langlands.Global.GeneralLinearResidual
