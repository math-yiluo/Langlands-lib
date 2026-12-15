import Langlands.Covering.KazhdanPatterson.KPRankTwoPoleWord
import Langlands.Covering.KazhdanPatterson.KPRankTwoLineFourier

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Langlands.KazhdanPatterson.RankTwoMoments

open _root_.MeasureTheory Filter Set
open scoped FourierTransform _root_.Topology Real

variable {I W : Type} {d e : I → ℝ → ℂ} {v : I → ℝ → W → Pair}

/-- The absolutely integrable remainder sought after subtracting the point
value times a self-dual Gaussian from a numerator. -/
def poleRemainder (f : ℝ → ℂ) (s : ℝ) : ℂ :=
  (f s - f 0 * Complex.exp (-π * (s : ℂ) ^ 2)) / (2 * π * Complex.I * s)

private theorem gaussian_pole (c : I → ℂ) (hc : Summable c) :
    IsPoleFamily (fun i (s : ℝ) => c i * Complex.exp (-π * (s : ℂ) ^ 2)) := by
  let g (s : ℝ) := Complex.exp (-π * (s : ℂ) ^ 2)
  have hg : Integrable g := integrable_cexp_neg_mul_sq (b := π) (by simp [Real.pi_pos])
  have hg' : 𝓕 g = g := by
    simpa [g] using fourier_gaussian_pi (b := 1) (by simp)
  have h (i : I) : 𝓕 (fun s => c i * g s) = fun t => c i * g t := by
    funext t
    conv_rhs => rw [← hg']
    rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
      ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun _ => mul_left_comm _ _ _)
  change IsPoleFamily (fun i s => c i * g s)
  refine ⟨fun i => hg.const_mul _, fun i => by unfold g; fun_prop, fun i => ?_, ?_⟩
  · rw [h]
    exact hg.const_mul _
  · simp_rw [h, norm_mul, integral_const_mul]
    exact hc.norm.mul_right _

private theorem integrable_poleKernel_mul {f : ℝ → ℂ} (hf : Integrable f) (R : ℝ) :
    Integrable fun s => f s * poleKernel R s := by
  let g := (Ioc (-R) R).indicator fun _ => (1 : ℂ)
  have hg : Integrable g :=
    (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
  have h : Continuous (poleKernel R) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hg
  exact hf.mul_bdd (c := ∫ t, ‖g t‖) h.aestronglyMeasurable
    (ae_of_all _ fun s => Real.norm_fourier_le_integral_norm g s)

private theorem integrable_phase_mul {f : ℝ → ℂ} (hf : Integrable f) (R : ℝ) :
    Integrable fun s : ℝ => Complex.exp (↑(-2 * π * s * R) * Complex.I) • f s := by
  simp only [smul_eq_mul]
  refine hf.bdd_mul (c := 1) (by fun_prop) (ae_of_all _ fun s => ?_)
  rw [Complex.norm_exp_ofReal_mul_I]

/-- The two numerators on a line can differ away from zero. -/
def pairedPole (f g : ℝ → ℂ) (R s : ℝ) : ℂ :=
  (Complex.exp (2 * π * Complex.I * R * s) * f s -
    Complex.exp (-(2 * π * Complex.I * R * s)) * g s) / (2 * π * Complex.I * s)

private theorem integral_pairedPole {f g a : ℝ → ℂ} (h : f 0 = g 0)
    (hf : Integrable fun s => a s * poleRemainder f s)
    (hg : Integrable fun s => a s * poleRemainder g s)
    (ha : Integrable fun s => a s * (f 0 * Complex.exp (-π * (s : ℂ)^2)))
    {R : ℝ} (hR : 0 ≤ R) :
    (∫ s, a s * pairedPole f g R s) =
      (∫ s, a s * (f 0 * Complex.exp (-π * (s : ℂ)^2)) * poleKernel R s) +
      𝓕 (fun s => a s * poleRemainder f s) (-R) - 𝓕 (fun s => a s * poleRemainder g s) R := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
    ← integral_add (integrable_poleKernel_mul ha R) (integrable_phase_mul hf (-R))]
  erw [
    ← integral_sub ((integrable_poleKernel_mul ha R).add (integrable_phase_mul hf (-R)))
      (integrable_phase_mul hg R)]
  apply integral_congr_ae
  simp only [Pi.add_apply]
  filter_upwards [volume.ae_ne (0 : ℝ)] with s hs
  rw [pairedPole, poleKernel_eq hR hs, poleRemainder, poleRemainder, ← h]
  simp only [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
  rw [show -(2 : ℂ) * π * s * -(R : ℂ) * Complex.I = 2 * π * Complex.I * R * s by ring,
    show -(2 : ℂ) * π * s * R * Complex.I = -(2 * π * Complex.I * R * s) by ring]
  ring

/-- The nondecaying contribution comes only from the common point value.
The two divided differences need only joint L¹ bounds. -/
theorem tendsto_tsum_pairedPole (hv : ∀ i w, UnitaryLine fun s => v i s w)
    (heq : ∀ i, d i 0 = e i 0) (h0 : Summable fun i => d i 0)
    (hd : ∀ i, Integrable (poleRemainder (d i))) (he : ∀ i, Integrable (poleRemainder (e i)))
    (sd : Summable fun i => ∫ s, ‖poleRemainder (d i) s‖)
    (se : Summable fun i => ∫ s, ‖poleRemainder (e i) s‖)
    (l : List (W × ℕ × ℤ)) :
    Tendsto (fun R => ∑' i, ∫ s, word l (v i s) * pairedPole (d i) (e i) R s)
      atTop (𝓝 (∑' i, word l (v i 0) * d i 0)) := by
  let g (i : I) (s : ℝ) := d i 0 * Complex.exp (-π * (s : ℂ) ^ 2)
  have hg : IsPoleFamily g := gaussian_pole _ h0
  have hw := hg.word_mul hv l
  have ha := lineFourierSum_tendsto hv hd sd (ξ := fun R _ => -R) (l := atTop)
    (fun _ => tendsto_neg_atTop_atBot.mono_right atBot_le_cocompact) l
  have hb := lineFourierSum_tendsto hv he se (ξ := fun R _ => R) (l := atTop)
    (fun _ => tendsto_id.mono_right atTop_le_cocompact) l
  have h := ((hg.tendsto_word hv l).add ha).sub hb
  simp only [show ∀ i, g i 0 = d i 0 by intro i; simp [g], add_zero, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  have hs : Summable fun i => ∫ s, word l (v i s) * g i s * poleKernel R s :=
    hw.2.2.2.of_norm_bounded fun i =>
      norm_integral_mul_poleKernel_le (hw.1 i) (hw.2.2.1 i) hR
  have hx := ((hs.hasSum.add (lineFourierSum_summable hv hd sd (fun _ => -R) l).hasSum).sub
    (lineFourierSum_summable hv he se (fun _ => R) l).hasSum)
  refine hx.tsum_eq.symm.trans (tsum_congr fun i => ?_)
  exact (integral_pairedPole (a := fun s => word l (v i s)) (heq i)
    ((unitaryLine_word_integrable hv hd sd l).1 i)
    ((unitaryLine_word_integrable hv he se l).1 i) (hw.1 i) hR).symm

end Langlands.KazhdanPatterson.RankTwoMoments
