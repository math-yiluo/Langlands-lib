import Langlands.Covering.KazhdanPatterson.KPRankTwoPoleEstimate
import Langlands.Covering.KazhdanPatterson.KPRankTwoSeriesTail

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology Real
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Langlands.KazhdanPatterson.RankTwoMoments
variable {I : Type} {p q : I → ℝ → ℂ}

/-- Sum of integrals in the real line coordinate, before the spectral measure
and central measure normalizations. -/
def lineSum (p : I → ℝ → ℂ) : ℂ := ∑' i, ∫ t, p i t

theorem SeriesIntegrable.of_norm (hp : ∀ i, Integrable (p i))
    (hs : Summable fun i => ∫ t, ‖p i t‖) : SeriesIntegrable volume p := by
  refine ⟨?_, hp⟩
  simp_rw [← ofReal_integral_norm_eq_lintegral_enorm (hp _)]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => integral_nonneg fun _ => norm_nonneg _) hs]
  exact ENNReal.ofReal_lt_top

theorem SeriesIntegrable.norm_summable (hp : SeriesIntegrable volume p) :
    Summable fun i => ∫ t, ‖p i t‖ :=
  (ENNReal.summable_toReal hp.1.ne).congr fun i =>
    (integral_norm_eq_lintegral_enorm (hp.2 i).1).symm

theorem SeriesIntegrable.hasSum (hp : SeriesIntegrable volume p) :
    HasSum (fun i => ∫ t, p i t) (lineSum p) :=
  (hp.norm_summable.of_norm_bounded (fun _ => norm_integral_le_integral_norm _)).hasSum

theorem SeriesIntegrable.sub (hp : SeriesIntegrable volume p) (hq : SeriesIntegrable volume q) :
    SeriesIntegrable volume fun i s => p i s - q i s := by
  refine .of_norm (fun i => (hp.2 i).sub (hq.2 i)) (Summable.of_nonneg_of_le
    (fun _ => integral_nonneg fun _ => norm_nonneg _) ?_ (hp.norm_summable.add hq.norm_summable))
  intro i
  rw [← integral_add (hp.2 i).norm (hq.2 i).norm]
  exact integral_mono ((hp.2 i).sub (hq.2 i)).norm ((hp.2 i).norm.add (hq.2 i).norm)
    fun _ => norm_sub_le _ _

theorem SeriesIntegrable.bdd_mul (hp : SeriesIntegrable volume p) {b : I → ℝ → ℂ}
    (hm : ∀ i, AEStronglyMeasurable (b i) volume) {C : ℝ} (hb : ∀ i s, ‖b i s‖ ≤ C) :
    SeriesIntegrable volume fun i s => b i s * p i s := by
  have hi (i) := (hp.2 i).bdd_mul (hm i) (ae_of_all _ (hb i))
  refine .of_norm hi (Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
    ?_ (hp.norm_summable.mul_left C))
  intro i
  rw [← integral_const_mul]
  apply integral_mono (hi i).norm ((hp.2 i).norm.const_mul C)
  intro s
  simp only [norm_mul]
  exact mul_le_mul_of_nonneg_right (hb i s) (norm_nonneg _)

theorem SeriesIntegrable.const_mul (hp : SeriesIntegrable volume p) (c : ℂ) :
    SeriesIntegrable volume fun i s => c * p i s :=
  hp.bdd_mul (b := fun _ _ => c) (fun _ => aestronglyMeasurable_const) (C := ‖c‖) (fun _ _ => le_rfl)

theorem lineSum_congr (he : ∀ᵐ s ∂volume, ∀ i, p i s = q i s) : lineSum p = lineSum q :=
  tsum_congr fun i => integral_congr_ae (he.mono fun _ hs => hs i)

theorem lineSum_const_mul (c : ℂ) (p : I → ℝ → ℂ) :
    lineSum (fun i s => c * p i s) = c * lineSum p := by
  simp only [lineSum, integral_const_mul, tsum_mul_left]

theorem lineSum_sub (hp : SeriesIntegrable volume p) (hq : SeriesIntegrable volume q) :
    lineSum (fun i s => p i s - q i s) = lineSum p - lineSum q := by
  refine HasSum.unique (hp.sub hq).hasSum ?_
  exact (hp.hasSum.sub hq.hasSum).congr_fun fun i => integral_sub (hp.2 i) (hq.2 i)

private theorem pole_phase (hp : SeriesIntegrable volume p) (R : ℝ) :
    SeriesIntegrable volume fun i (s : ℝ) => Complex.exp (2 * π * Complex.I * R * s) * p i s := by
  refine hp.bdd_mul (b := fun _ (s : ℝ) => Complex.exp (2 * π * Complex.I * R * s)) (fun _ => by fun_prop) (C := 1) (fun _ s => ?_)
  rw [show 2 * π * Complex.I * R * s = ↑(2 * π * R * s) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private theorem pole_gaussian (h : Summable fun i => p i 0) (R : ℝ) :
    SeriesIntegrable volume (fun i s => poleKernel R s * (p i 0 * Complex.exp (-π * (s : ℂ)^2))) := by
  let g := (Ioc (-R) R).indicator fun _ => (1 : ℂ)
  have hg : Integrable g :=
    (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
  have hc : Continuous (poleKernel R) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hg
  have ha : Integrable (fun s : ℝ => Complex.exp (-π * (s : ℂ)^2)) :=
    integrable_cexp_neg_mul_sq (b := π) (by simp [Real.pi_pos])
  refine SeriesIntegrable.bdd_mul (b := fun _ => poleKernel R) ?_
    (fun _ => hc.aestronglyMeasurable) (fun _ s => Real.norm_fourier_le_integral_norm g s)
  refine .of_norm (fun i => ha.const_mul (p i 0)) ?_
  simp_rw [norm_mul, integral_const_mul]
  exact h.norm.mul_right _

/-- Absolute integrability of the paired poles at each nonnegative radius,
including the sum over the whole inducing basis. -/
theorem IsPoleNumerator.paired (hp : IsPoleNumerator p) (hq : IsPoleNumerator q)
    (h : ∀ i, p i 0 = q i 0) {R : ℝ} (hR : 0 ≤ R) :
    SeriesIntegrable volume fun i => pairedPole (p i) (q i) R := by
  have ha := pole_phase (SeriesIntegrable.of_norm hp.remainder.1 hp.remainder.2) R
  have hb := pole_phase (SeriesIntegrable.of_norm hq.remainder.1 hq.remainder.2) (-R)
  have hg := pole_gaussian (p := p) hp.2.2.1 R
  refine (hg.sub (hb.sub ha)).congr ?_
  filter_upwards [volume.ae_ne (0 : ℝ)] with s hs i
  rw [pairedPole, poleKernel_eq hR hs, poleRemainder, poleRemainder, ← h, Complex.ofReal_neg,
    show 2 * π * Complex.I * -(R : ℂ) * s = -(2 * π * Complex.I * R * s) by ring]
  ring

theorem IsPoleNumerator.tendsto_lineSum (hp : IsPoleNumerator p) (hq : IsPoleNumerator q)
    (h : ∀ i, p i 0 = q i 0) :
    Tendsto (fun R => lineSum fun i => pairedPole (p i) (q i) R) atTop (𝓝 (∑' i, p i 0)) := by
  simpa only [lineSum, word, List.map_nil, List.prod_nil, one_mul] using
    hp.tendsto (v := fun _ _ (w : Empty) => w.elim) hq h (fun _ w => w.elim) []

end Langlands.KazhdanPatterson.RankTwoMoments
