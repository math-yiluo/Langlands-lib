import Langlands.Covering.KazhdanPatterson.KPRankTwoPoleIntegral
import Langlands.Covering.KazhdanPatterson.KPRankTwoStandardUnitarity

noncomputable section
open MeasureTheory Filter Set
open scoped Topology Real
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Langlands.KazhdanPatterson.RankTwoMoments
variable {I : Type}

/-- Exact large-radius diagonal and absolute integrability of the whole
truncated family, before separating the nonoscillatory coefficients. -/
def DiagonalExpansion (P : ℝ → I → ℝ → ℂ) (a b c d : I → ℝ → ℂ) : Prop :=
  (∀ i, c i 0 = d i 0) ∧ ∀ᶠ R : ℝ in atTop, SeriesIntegrable volume (P R) ∧
    ∀ i t, t ≠ 0 → P R i t = 2 * R * a i t + b i t + π * pairedPole (c i) (d i) (R / π) t

variable {P : ℝ → I → ℝ → ℂ} {a b c d : I → ℝ → ℂ}

/-- A uniform exact diagonal gives a joint expansion for the inducing basis. -/
theorem DiagonalExpansion.of_exact {Q : I → ℝ → ℝ → ℝ → ℂ}
    {u v w z : I → ℝ → ℝ → ℂ} {R₀ : ℝ}
    (h : ∀ i, ExactDiagonal R₀ (Q i) (u i) (v i) (w i) (z i))
    (he : ∀ i, w i 0 0 = z i 0 0)
    (hp : ∀ᶠ R : ℝ in atTop, SeriesIntegrable volume fun i t => Q i R t t) :
    DiagonalExpansion (fun R i t => Q i R t t) (fun i t => u i t t)
      (fun i t => (deriv (fun x => u i x t) t - deriv (fun x => v i x t) t) / Complex.I)
      (fun i t => w i t t) (fun i t => z i t t) := by
  refine ⟨he, ?_⟩
  filter_upwards [hp, eventually_gt_atTop R₀] with R hR hr
  exact ⟨hR, fun i t ht => h i R hr t ht⟩

/-- Removing the pole at two radii a unit apart recovers the slope and then
the constant density, with absolute integrability for both. -/
theorem DiagonalExpansion.integrable (h : DiagonalExpansion P a b c d)
    (hc : IsPoleNumerator c) (hd : IsPoleNumerator d) :
    SeriesIntegrable volume a ∧ SeriesIntegrable volume b := by
  let L (R : ℝ) (i : I) (t : ℝ) := 2 * (R : ℂ) * a i t + b i t
  have hl : ∀ᶠ R in atTop, SeriesIntegrable volume (L R) := by
    filter_upwards [h.2, eventually_ge_atTop 0] with R hR hr
    have hs := hc.paired hd h.1 (div_nonneg hr Real.pi_pos.le)
    refine (hR.1.sub (hs.const_mul π)).congr ?_
    filter_upwards [volume.ae_ne (0 : ℝ)] with t ht i
    rw [hR.2 i t ht, add_sub_cancel_right]
  obtain ⟨R, hR⟩ := eventually_atTop.1 hl
  have h₀ := hR R le_rfl
  have h₁ := hR (R + 1) (le_add_of_nonneg_right zero_le_one)
  have ha : SeriesIntegrable volume a := by
    refine ((h₁.sub h₀).const_mul (1 / 2)).congr (ae_of_all _ fun t i => ?_)
    unfold L
    push_cast
    ring
  refine ⟨ha, (h₀.sub (ha.const_mul (2 * R))).congr (ae_of_all _ fun t i => ?_)⟩
  unfold L
  ring

/-- The derivative term is integrated as an ordinary density. Only the
common point value of the two numerators contributes to the pole limit. -/
theorem DiagonalExpansion.tendsto (h : DiagonalExpansion P a b c d)
    (hc : IsPoleNumerator c) (hd : IsPoleNumerator d) :
    Tendsto (fun R : ℝ => lineSum (P R) - (R : ℂ) * (2 * lineSum a)) atTop
      (𝓝 (lineSum b + π * ∑' i, c i 0)) := by
  obtain ⟨ha, hb⟩ := h.integrable hc hd
  have hp := (hc.tendsto_lineSum hd h.1).comp (tendsto_id.atTop_div_const Real.pi_pos)
  refine ((hp.const_mul (π : ℂ)).const_add (lineSum b)).congr' ?_
  filter_upwards [h.2, eventually_ge_atTop 0] with R hR hr
  let p (i : I) := pairedPole (c i) (d i) (R / π)
  have hs : SeriesIntegrable volume p := hc.paired hd h.1 (div_nonneg hr Real.pi_pos.le)
  have he : lineSum (fun i t => P R i t - π * p i t) =
      lineSum (fun i t => 2 * (R : ℂ) * a i t - (-1 : ℂ) * b i t) := by
    apply lineSum_congr
    filter_upwards [volume.ae_ne (0 : ℝ)] with t ht i
    rw [hR.2 i t ht]
    unfold p
    ring
  rw [lineSum_sub hR.1 (hs.const_mul π), lineSum_sub (ha.const_mul (2 * R)) (hb.const_mul (-1)),
    lineSum_const_mul, lineSum_const_mul, lineSum_const_mul] at he
  change lineSum b + π * lineSum p = _
  linear_combination -he

/-- Pass to the cutoff integral with its prescribed normalization. -/
theorem DiagonalExpansion.cutoff (h : DiagonalExpansion P a b c d)
    (hc : IsPoleNumerator c) (hd : IsPoleNumerator d) {F : ℝ → ℂ} {m : ℂ}
    (hf : Tendsto (fun R => lineSum (P R) / m - F R) atTop (𝓝 0)) :
    Tendsto (fun R : ℝ => F R - (R : ℂ) * (2 * lineSum a / m)) atTop
      (𝓝 ((lineSum b + π * ∑' i, c i 0) / m)) := by
  have ht := ((h.tendsto hc hd).div_const m).sub hf
  rw [sub_zero] at ht
  exact ht.congr' (Eventually.of_forall fun _ => by dsimp; ring)

end Langlands.KazhdanPatterson.RankTwoMoments
