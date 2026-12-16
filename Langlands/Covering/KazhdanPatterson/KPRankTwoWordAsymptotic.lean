import Langlands.Covering.KazhdanPatterson.KPRankTwoWeylCutoff
import Langlands.Covering.KazhdanPatterson.KPLinearCutoffLimit

noncomputable section
open MeasureTheory Filter Set
open scoped Topology Real
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Langlands.KazhdanPatterson.RankTwoMoments
variable {I W : Type} {P : ℝ → I → ℝ → ℂ} {a b c d : I → ℝ → ℂ}
  {v : I → ℝ → W → Pair}
local notation "Words" => List (W × ℕ × ℤ)

theorem SeriesIntegrable.word_mul (ha : SeriesIntegrable volume a)
    (hv : ∀ i w, UnitaryLine fun s => v i s w) (l : Words) :
    SeriesIntegrable volume fun i t => word l (v i t) * a i t := by
  obtain ⟨B, h, hb⟩ := unitaryLine_word_bound hv l
  exact ha.bdd_mul (fun i => (h i).aestronglyMeasurable) hb

/-- Inserting a word into the spectral integral only requires the pole estimates
for the two original numerators. -/
theorem DiagonalExpansion.tendsto_word (h : DiagonalExpansion P a b c d)
    (hc : IsPoleNumerator c) (hd : IsPoleNumerator d)
    (hv : ∀ i w, UnitaryLine fun s => v i s w) (l : Words) :
    Tendsto (fun R : ℝ => lineSum (fun i t => word l (v i t) * P R i t) -
        (R : ℂ) * (2 * lineSum (fun i t => word l (v i t) * a i t))) atTop
      (𝓝 (lineSum (fun i t => word l (v i t) * b i t) + π * ∑' i, word l (v i 0) * c i 0)) := by
  obtain ⟨ha, hb⟩ := h.integrable hc hd
  let u (i : I) (t : ℝ) := word l (v i t)
  have hp := (hc.tendsto hd h.1 hv l).comp (tendsto_id.atTop_div_const Real.pi_pos)
  refine ((hp.const_mul (π : ℂ)).const_add (lineSum (fun i t => u i t * b i t))).congr' ?_
  filter_upwards [h.2, eventually_ge_atTop 0] with R hR hr
  let p (i : I) := pairedPole (c i) (d i) (R / π)
  have hs : SeriesIntegrable volume p := hc.paired hd h.1 (div_nonneg hr Real.pi_pos.le)
  have he : lineSum (fun i t => u i t * P R i t - π * (u i t * p i t)) =
      lineSum (fun i t => 2 * (R : ℂ) * (u i t * a i t) - (-1 : ℂ) * (u i t * b i t)) := by
    apply lineSum_congr
    filter_upwards [volume.ae_ne (0 : ℝ)] with t ht i
    rw [hR.2 i t ht]
    unfold p
    ring
  rw [lineSum_sub (hR.1.word_mul hv l) ((hs.word_mul hv l).const_mul π),
    lineSum_sub ((ha.word_mul hv l).const_mul (2 * R)) ((hb.word_mul hv l).const_mul (-1)),
    lineSum_const_mul, lineSum_const_mul, lineSum_const_mul] at he
  change lineSum (fun i t => word l (v i t) * b i t) + π * lineSum (fun i t => word l (v i t) * p i t) = _
  linear_combination -he

/-- Contribution from the common point value at the Weyl fixed parameter. -/
def weylAtom (v : I → ℝ → W → Pair) (c : I → ℝ → ℂ) (m : ℂ) (l : Words) : ℂ :=
  (π * ∑' i, word l (v i 0) * c i 0) / m

variable {m : ℂ} {F : ℝ → List (W × ℕ × ℤ) → ℂ}

/-- The remaining constant term has a common family of line densities. -/
theorem DiagonalExpansion.lineAsymptotic (h : DiagonalExpansion P a b c d)
    (hc : IsPoleNumerator c) (hd : IsPoleNumerator d)
    (hv : ∀ i w, UnitaryLine fun s => v i s w)
    (hf : ∀ l, Tendsto (fun R => lineSum (fun i t => word l (v i t) * P R i t) / m - F R l)
      atTop (𝓝 0)) : LineAsymptotic atTop id (fun R l => F R l - weylAtom v c m l) := by
  have hb := (h.integrable hc hd).2
  have hm := hb.const_mul m⁻¹
  let t (l : Words) := lineSum (fun i x => word l (v i x) * (m⁻¹ * b i x))
  have he (l : Words) : t l = lineSum (fun i x => word l (v i x) * b i x) / m := by
    rw [div_eq_inv_mul, ← lineSum_const_mul]
    apply lineSum_congr
    exact ae_of_all _ fun x i => by ring
  refine ⟨t, ⟨I, v, fun i x => m⁻¹ * b i x, hv, hm.2, hm.norm_summable,
    fun l => (hm.word_mul hv l).hasSum⟩, fun l => ?_⟩
  refine ⟨2 * lineSum (fun i x => word l (v i x) * a i x) / m, ?_⟩
  rw [he]
  have ht := (((h.tendsto_word hc hd hv l).div_const m).sub (hf l)).sub_const (weylAtom v c m l)
  rw [sub_zero, add_div, show (π * ∑' i, word l (v i 0) * c i 0) / m = weylAtom v c m l from rfl,
    add_sub_cancel_right] at ht
  exact ht.congr' (Eventually.of_forall fun R => by dsimp; ring)

theorem differentiable_word (hv : ∀ i w, UnitaryLine fun s => v i s w) (i : I) (l : Words) :
    Differentiable ℝ (fun x => word l (v i x)) := by
  induction l with
  | nil => exact differentiable_const _
  | cons a l ih =>
    obtain ⟨p, n, k⟩ := a
    obtain ⟨δ, ω, θ, _, _, h⟩ := (hv i p).values
    change Differentiable ℝ (fun s => trace (v i s p) ^ n * det (v i s p) ^ k * word l (v i s))
    apply Differentiable.mul _ ih
    simp_rw [fun s => (h s).1, fun s => (h s).2]
    fun_prop

variable {A : I → Bool → Bool → ℝ → ℝ → ℂ}

/-- Cancellation of the differentiated Hecke factor between the two
same-sign terms of the Weyl expansion. -/
theorem WeylCutoff.density_mul {f : ℝ → ℂ} (h : WeylCutoff A m f)
    {u : I → ℝ → ℂ} (hu : ∀ i, Differentiable ℝ (u i)) (i : I) (t : ℝ) :
    weylDensity (fun j b b' x y => u j x * A j b b' x y) i t = u i t * weylDensity A i t := by
  have hdiff (b : Bool) : DifferentiableAt ℝ (fun x => A i b b x t) t :=
    ((h.1 i b b).differentiable one_ne_zero (t, t)).comp (f := fun x : ℝ => (x, t)) t
      (differentiableAt_id.prodMk (differentiableAt_const t))
  unfold weylDensity
  rw [deriv_fun_mul (hu i t) (hdiff false), deriv_fun_mul (hu i t) (hdiff true)]
  rw [h.2.1 i t]
  ring

/-- It suffices to know the Hecke action on the four coefficients. Each word
may have its own onset of exactness and its own truncation error. -/
theorem lineAsymptotic_of_weylCutoff
    (hv : ∀ i w, UnitaryLine fun s => v i s w)
    (hf : ∀ l, WeylCutoff (fun j b b' s t => word l (v j s) * A j b b' s t) m (fun R => F R l))
    (hc : IsPoleNumerator fun i t => A i false true t t)
    (hd : IsPoleNumerator fun i t => A i true false t t) :
    LineAsymptotic atTop id (fun R l => F R l - weylAtom v (fun i t => A i false true t t) m l) := by
  have h : WeylCutoff A m (fun R => F R []) := by simpa only [word, List.map_nil, List.prod_nil, one_mul] using hf []
  obtain ⟨P, hp, -⟩ := h.2.2
  refine hp.lineAsymptotic hc hd hv fun l => ?_
  obtain ⟨Q, hq, ht⟩ := (hf l).2.2
  refine ht.congr' ?_
  filter_upwards [hp.2, hq.2] with R hP hQ
  have he : lineSum (Q R) = lineSum (fun i t => word l (v i t) * P R i t) := by
    apply lineSum_congr
    filter_upwards [volume.ae_ne (0 : ℝ)] with t ht i
    rw [hQ.2 i t ht, hP.2 i t ht,
      h.density_mul (u := fun j s => word l (v j s)) (fun j => differentiable_word hv j l)]
    unfold pairedPole
    ring
  rw [he]

end Langlands.KazhdanPatterson.RankTwoMoments
