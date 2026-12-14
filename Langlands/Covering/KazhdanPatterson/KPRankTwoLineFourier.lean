import Langlands.Covering.KazhdanPatterson.KPLinearCutoffLimit
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.Normed.Group.Tannery

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter
open scoped FourierTransform Topology

namespace Langlands.KazhdanPatterson.RankTwoMoments

variable {W L : Type} {v : L → ℝ → W → Pair} {d : L → ℝ → ℂ}
local notation "Words" => List (W × ℕ × ℤ)

/-- The sum of Fourier transforms of the densities weighted by an outside word,
evaluated at possibly different frequencies on the different lines. -/
def lineFourierSum (v : L → ℝ → W → Pair) (d : L → ℝ → ℂ) (ξ : L → ℝ) (w : Words) : ℂ :=
  ∑' i, 𝓕 (fun s => word w (v i s) * d i s) (ξ i)

theorem unitaryLine_word_bound (hv : ∀ i w, UnitaryLine fun s => v i s w) (w : Words) :
    ∃ B : ℝ, (∀ i, Continuous fun s => word w (v i s)) ∧ ∀ i s, ‖word w (v i s)‖ ≤ B := by
  induction w with
  | nil => exact ⟨1, fun _ => continuous_const, by simp [word]⟩
  | cons a w ih =>
    obtain ⟨p, m, k⟩ := a
    obtain ⟨B, hc, hb⟩ := ih
    refine ⟨2 ^ m * B, fun i => ?_, fun i s => ?_⟩
    · obtain ⟨δ, ω, θ, _, _, h⟩ := (hv i p).values
      change Continuous (fun s => trace (v i s p) ^ m * det (v i s p) ^ k * word w (v i s))
      apply Continuous.mul _ (hc i)
      simp_rw [fun s => (h s).1, fun s => (h s).2]
      fun_prop
    · have hp := (hv i p).bounds s
      change ‖trace (v i s p) ^ m * det (v i s p) ^ k * word w (v i s)‖ ≤ _
      rw [norm_mul, norm_mul, norm_zpow, hp.1.1, one_zpow, mul_one, norm_pow]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hp.2 m) (hb i s)
        (norm_nonneg _) (by positivity)

theorem unitaryLine_word_integrable (hv : ∀ i w, UnitaryLine fun s => v i s w)
    (hd : ∀ i, Integrable (d i)) (hs : Summable fun i => ∫ s, ‖d i s‖) (w : Words) :
    (∀ i, Integrable fun s => word w (v i s) * d i s) ∧
    Summable fun i => ∫ s, ‖word w (v i s) * d i s‖ := by
  obtain ⟨B, hc, hb⟩ := unitaryLine_word_bound hv w
  have h (i : L) (s : ℝ) : ‖word w (v i s) * d i s‖ ≤ B * ‖d i s‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb i s) (norm_nonneg _)
  have hi (i : L) : Integrable fun s => word w (v i s) * d i s :=
    ((hd i).norm.const_mul B).mono' ((hc i).aestronglyMeasurable.mul (hd i).aestronglyMeasurable)
      (ae_of_all _ (h i))
  refine ⟨hi, Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) ?_
    (hs.mul_left B)⟩
  intro i
  rw [← integral_const_mul]
  exact integral_mono (hi i).norm ((hd i).norm.const_mul B) (h i)

variable (hv : ∀ i w, UnitaryLine fun s => v i s w)
    (hd : ∀ i, Integrable (d i)) (hs : Summable fun i => ∫ s, ‖d i s‖)
include hv hd hs

theorem lineFourierSum_summable (ξ : L → ℝ) (w : Words) :
    Summable fun i => 𝓕 (fun s => word w (v i s) * d i s) (ξ i) :=
  (unitaryLine_word_integrable hv hd hs w).2.of_norm_bounded
    (fun _ => Real.norm_fourier_le_integral_norm _ _)

theorem lineFourierSum_zero : LineTrace (lineFourierSum v d 0) := by
  refine ⟨L, v, d, hv, hd, hs, fun w => ?_⟩
  simpa [lineFourierSum, Real.fourier_eq']
    using (lineFourierSum_summable hv hd hs 0 w).hasSum

variable {α : Type} {l : Filter α} {ξ : α → L → ℝ}

theorem lineFourierSum_tendsto (hξ : ∀ i, Tendsto (fun n => ξ n i) l (cocompact ℝ))
    (w : Words) : Tendsto (fun n => lineFourierSum v d (ξ n) w) l (𝓝 0) := by
  have ht := tendsto_tsum_of_dominated_convergence
    (f := fun n i => 𝓕 (fun s => word w (v i s) * d i s) (ξ n i)) (g := fun _ => (0 : ℂ))
    (unitaryLine_word_integrable hv hd hs w).2
    (fun i => (Real.zero_at_infty_fourier _).comp (hξ i))
    (Eventually.of_forall fun _ _ => Real.norm_fourier_le_integral_norm _ _)
  simpa only [lineFourierSum, tsum_zero] using ht

/-- A summable line family as constant term and oscillations at escaping
frequencies suffice for the required asymptotic. The oscillating densities
can be on different lines. -/
theorem LineAsymptotic.of_fourier {J : Type} {u : J → ℝ → W → Pair} {e : J → ℝ → ℂ}
    {η : α → J → ℝ} {F : α → Words → ℂ} {r : α → ℝ}
    (hu : ∀ i w, UnitaryLine fun s => u i s w) (he : ∀ i, Integrable (e i))
    (hs' : Summable fun i => ∫ s, ‖e i s‖)
    (hη : ∀ i, Tendsto (fun n => η n i) l (cocompact ℝ))
    (hex : ∀ w, ∃ a : ℂ, Tendsto (fun n => F n w - (r n : ℂ) * a -
      lineFourierSum v d 0 w - lineFourierSum u e (η n) w) l (𝓝 0)) :
    LineAsymptotic l r F := by
  refine ⟨_, lineFourierSum_zero hv hd hs, fun w => ?_⟩
  obtain ⟨a, ha⟩ := hex w
  refine ⟨a, ?_⟩
  have h := (ha.add (lineFourierSum_tendsto hu he hs' hη w)).add_const (lineFourierSum v d 0 w)
  simpa only [sub_add_cancel, zero_add] using h

end Langlands.KazhdanPatterson.RankTwoMoments
