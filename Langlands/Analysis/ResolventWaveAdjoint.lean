import Langlands.Analysis.ResolventWaveAverage
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Adjoints of resolvent wave averages

The wave at each real time is self-adjoint. The adjoint of a time average
is obtained by conjugating its profile.
-/

noncomputable section

open Function MeasureTheory
open scoped InnerProductSpace ContDiff

set_option autoImplicit false

namespace Langlands.Analysis.ResolventWave

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : H →L[ℂ] H} (hS : S.IsPositive)

theorem isSelfAdjoint_wave (hd : DenseRange S) (b t : ℝ) :
    IsSelfAdjoint (wave hS b t) := by
  have hD : star (displacement hS b t) = displacement hS b t := by
    rw [displacement, ← map_star]
    congr 1
  have hS₂ : star (S ^ 2) = S ^ 2 := by rw [star_pow, hS.isSelfAdjoint.star_eq]
  have he : wave hS b t * S ^ 2 = displacement hS b t := by
    ext x
    exact wave_apply_sq hS hd b t x
  have hc : Commute (wave hS b t) (S ^ 2) := (wave_commute hS hd (Commute.refl S) b t).pow_right 2
  have hmul : star (wave hS b t) * S ^ 2 = wave hS b t * S ^ 2 := by
    calc
      star (wave hS b t) * S ^ 2 = star (S ^ 2 * wave hS b t) := by rw [star_mul, hS₂]
      _ = star (displacement hS b t) := by rw [← hc.eq, he]
      _ = _ := hD.trans he.symm
  have hd₂ : DenseRange ((S ^ 2 : H →L[ℂ] H) : H → H) := by
    rw [pow_two]
    exact hd.comp hd S.continuous
  apply DFunLike.coe_injective
  refine (star (wave hS b t)).continuous.ext_on hd₂ (wave hS b t).continuous ?_
  rintro _ ⟨x, rfl⟩
  exact DFunLike.congr_fun hmul x

theorem inner_wave_left_eq_right (hd : DenseRange S) (b t : ℝ) (x y : H) :
    ⟪wave hS b t x, y⟫_ℂ = ⟪x, wave hS b t y⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_left]
  change _ = ⟪star (wave hS b t) x, y⟫_ℂ
  rw [(isSelfAdjoint_wave hS hd b t).star_eq]

/-- Pointwise complex conjugation of the time profile. -/
def conjProfile (f : ℝ → ℂ) : ℝ → ℂ := fun t => star (f t)

theorem continuous_conjProfile {f : ℝ → ℂ} (hf : Continuous f) :
    Continuous (conjProfile f) :=
  hf.star

theorem contDiff_conjProfile {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (conjProfile f) :=
  Complex.conjCLE.contDiff.comp hf

@[simp] theorem support_conjProfile (f : ℝ → ℂ) :
    support (conjProfile f) = support f := by
  ext t
  simp [conjProfile, mem_support]

theorem hasCompactSupport_conjProfile {f : ℝ → ℂ} (hf : HasCompactSupport f) :
    HasCompactSupport (conjProfile f) := by
  simpa only [HasCompactSupport, tsupport, support_conjProfile] using hf

theorem adjoint_average (hd : DenseRange S) (b : ℝ) {f : ℝ → ℂ}
    (hf : Continuous f) (hc : HasCompactSupport f) :
    (average hS hd b f hf hc).adjoint =
      average hS hd b (conjProfile f) (continuous_conjProfile hf) (hasCompactSupport_conjProfile hc) := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left, average_apply, average_apply]
  have h₁ : Integrable (fun t => f t • wave hS b t y) :=
    (hf.smul (continuous_wave_apply hS hd b y)).integrable_of_hasCompactSupport hc.smul_right
  have h₂ : Integrable (fun t => conjProfile f t • wave hS b t x) :=
    Continuous.integrable_of_hasCompactSupport
      ((continuous_conjProfile hf).smul (continuous_wave_apply hS hd b x))
      (hasCompactSupport_conjProfile hc).smul_right
  rw [← integral_inner h₁ x, ← inner_conj_symm
    (∫ t : ℝ, conjProfile f t • wave hS b t x) y, ← integral_inner h₂ y]
  rw [← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  rw [inner_smul_right, inner_smul_right, map_mul, inner_conj_symm, inner_wave_left_eq_right hS hd]
  simp [conjProfile]

end Langlands.Analysis.ResolventWave
