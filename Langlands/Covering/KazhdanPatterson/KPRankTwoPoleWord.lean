import Langlands.Covering.KazhdanPatterson.KPRankTwoPoleKernel
import Langlands.Covering.KazhdanPatterson.KPRankTwoLineTrace

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Langlands.KazhdanPatterson.RankTwoMoments

open MeasureTheory Filter Set
open scoped FourierTransform _root_.Topology Real

variable {I W : Type} {d e : I → ℝ → ℂ}

/-- Sufficient regularity and joint Fourier bound for the numerator of
a paired oscillatory pole. -/
def IsPoleFamily (d : I → ℝ → ℂ) : Prop :=
  (∀ i, Integrable (d i)) ∧ (∀ i, ContinuousAt (d i) 0) ∧
  (∀ i, Integrable (𝓕 (d i))) ∧ Summable (fun i => ∫ t, ‖𝓕 (d i) t‖)

theorem IsPoleFamily.add (hd : IsPoleFamily d) (he : IsPoleFamily e) :
    IsPoleFamily (fun i s => d i s + e i s) := by
  have ha (i : I) : 𝓕 (fun s => d i s + e i s) = 𝓕 (d i) + 𝓕 (e i) :=
    VectorFourier.fourierIntegral_add (L := innerₗ ℝ) Real.continuous_fourierChar
      continuous_inner (hd.1 i) (he.1 i)
  refine ⟨fun i => (hd.1 i).add (he.1 i), fun i => (hd.2.1 i).add (he.2.1 i), ?_, ?_⟩
  · intro i
    rw [ha]
    exact (hd.2.2.1 i).add (he.2.2.1 i)
  · refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      ?_ (hd.2.2.2.add he.2.2.2)
    intro i
    rw [ha, ← integral_add (hd.2.2.1 i).norm (he.2.2.1 i).norm]
    exact integral_mono ((hd.2.2.1 i).add (he.2.2.1 i)).norm
      ((hd.2.2.1 i).norm.add (he.2.2.1 i).norm) fun _ => norm_add_le _ _

private theorem fourier_phase (c : ℂ) (a : ℝ) (f : ℝ → ℂ) :
    𝓕 (fun s => c * Complex.exp (↑(a * s) * Complex.I) * f s) =
      fun t => c * 𝓕 f (t - a / (2 * π)) := by
  funext t
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
    ← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun s => ?_
  simp only [smul_eq_mul]
  have he : -2 * π * s * (t - a / (2 * π)) = -2 * π * s * t + a * s := by
    field_simp
    ring
  rw [he, Complex.ofReal_add, add_mul, Complex.exp_add]
  ring

theorem IsPoleFamily.phase (hd : IsPoleFamily d) {c : I → ℂ} (hc : ∀ i, ‖c i‖ = 1)
    (a : I → ℝ) :
    IsPoleFamily (fun i s => c i * Complex.exp (↑(a i * s) * Complex.I) * d i s) := by
  have ht (i : I) : Continuous (fun s : ℝ => c i * Complex.exp (↑(a i * s) * Complex.I)) := by
    fun_prop
  refine ⟨fun i => (hd.1 i).bdd_mul (c := 1) (ht i).aestronglyMeasurable ?_,
    fun i => (ht i).continuousAt.mul (hd.2.1 i), ?_, ?_⟩
  · exact ae_of_all _ fun s => by rw [norm_mul, hc, Complex.norm_exp_ofReal_mul_I, one_mul]
  · intro i
    rw [fourier_phase]
    exact ((hd.2.2.1 i).comp_sub_right _).const_mul _
  · apply hd.2.2.2.congr
    intro i
    simp only [fourier_phase, norm_mul, hc, one_mul]
    exact (integral_sub_right_eq_self (fun t => ‖𝓕 (d i) t‖) _).symm

theorem IsPoleFamily.scale (hd : IsPoleFamily d) {c : I → ℂ} (hc : ∀ i, ‖c i‖ = 1) :
    IsPoleFamily (fun i s => c i * d i s) := by
  simpa using hd.phase hc (fun _ => 0)

private theorem pair_phases {v : ℝ → Pair} (hv : UnitaryLine v) :
    ∃ (a b : ℂ) (w : ℝ), ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ ∀ s,
      trace (v s) = a * Complex.exp (↑(w * s) * Complex.I) +
        b * Complex.exp (↑(-w * s) * Complex.I) ∧ det (v s) = a * b := by
  obtain ⟨δ, w, θ, hδ, _, h⟩ := hv
  refine ⟨δ * Complex.exp (↑θ * Complex.I), δ * Complex.exp (↑(-θ) * Complex.I), w,
    by rw [norm_mul, hδ, Complex.norm_exp_ofReal_mul_I, one_mul],
    by rw [norm_mul, hδ, Complex.norm_exp_ofReal_mul_I, one_mul], fun s => ?_⟩
  rw [trace, det, (h s).1, (h s).2]
  simp only [mul_assoc, ← Complex.exp_add, Complex.ofReal_add, Complex.ofReal_neg, neg_mul]
  constructor
  · congr 3 <;> ring
  · rw [mul_left_comm _ δ, mul_left_comm (Complex.exp _) δ, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 3
    ring

theorem IsPoleFamily.word_mul (hd : IsPoleFamily d) {v : I → ℝ → W → Pair}
    (hv : ∀ i w, UnitaryLine fun s => v i s w) (l : List (W × ℕ × ℤ)) :
    IsPoleFamily (fun i s => word l (v i s) * d i s) := by
  induction l with
  | nil => simpa [word] using hd
  | cons p l ih =>
    obtain ⟨w, m, k⟩ := p
    choose a b ω ha hb hp using fun i => pair_phases (hv i w)
    have ht : IsPoleFamily (fun i s =>
        trace (v i s w) ^ m * ((a i * b i) ^ k * (word l (v i s) * d i s))) := by
      induction m with
      | zero =>
        simp only [pow_zero, one_mul]
        exact ih.scale (c := fun i => (a i * b i) ^ k) fun i => by
          rw [norm_zpow, norm_mul, ha, hb, one_mul, one_zpow]
      | succ m hm =>
        have h := (hm.phase ha ω).add (hm.phase hb (fun i => -ω i))
        simp only [← add_mul, ← show ∀ i s, _ from fun i s => (hp i s).1] at h
        simp only [pow_succ', mul_assoc] at h ⊢
        exact h
    have he (i : I) (s : ℝ) :
        word ((w, m, k) :: l) (v i s) * d i s =
          trace (v i s w) ^ m * ((a i * b i) ^ k * (word l (v i s) * d i s)) := by
      simp only [word, List.map_cons, List.prod_cons, (hp i s).2, mul_assoc]
    simp_rw [he]
    exact ht

theorem IsPoleFamily.summable_word (hd : IsPoleFamily d) {v : I → ℝ → W → Pair}
    (hv : ∀ i w, UnitaryLine fun s => v i s w) (l : List (W × ℕ × ℤ)) :
    Summable fun i => word l (v i 0) * d i 0 := by
  have h := hd.word_mul hv l
  exact summable_poleValues h.1 h.2.2.1 h.2.1 h.2.2.2

theorem IsPoleFamily.tendsto_word (hd : IsPoleFamily d) {v : I → ℝ → W → Pair}
    (hv : ∀ i w, UnitaryLine fun s => v i s w) (l : List (W × ℕ × ℤ)) :
    Tendsto (fun R => ∑' i, ∫ s, word l (v i s) * d i s * poleKernel R s) atTop
      (𝓝 (∑' i, word l (v i 0) * d i 0)) := by
  have h := hd.word_mul hv l
  exact tendsto_tsum_mul_poleKernel h.1 h.2.2.1 h.2.1 h.2.2.2

theorem IsPoleFamily.tendsto_sub_of_match {J : Type} {g : J → ℝ → ℂ}
    (hd : IsPoleFamily d) (hg : IsPoleFamily g) {v : I → ℝ → W → Pair} {u : J → ℝ → W → Pair}
    (hv : ∀ i w, UnitaryLine fun s => v i s w) (hu : ∀ j w, UnitaryLine fun s => u j s w)
    (l : List (W × ℕ × ℤ)) (h : (∑' i, word l (v i 0) * d i 0) = ∑' j, word l (u j 0) * g j 0) :
    Tendsto (fun R => (∑' i, ∫ s, word l (v i s) * d i s * poleKernel R s) -
      ∑' j, ∫ s, word l (u j s) * g j s * poleKernel R s) atTop (𝓝 0) := by
  simpa only [h, sub_self] using (hd.tendsto_word hv l).sub (hg.tendsto_word hu l)

end Langlands.KazhdanPatterson.RankTwoMoments
