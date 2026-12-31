import Langlands.Covering.KazhdanPatterson.KPRankTwoWeylDifferenceSeries

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open MeasureTheory Filter Topology
open scoped Real FourierTransform
namespace Langlands.KazhdanPatterson.RankTwoMoments.WeylDifference

variable {W I : Type} {a b c d p : I → ℝ → ℂ} {v : I → ℝ → W → Pair}
local notation "Words" => List (W × ℕ × ℤ)

/-- Insertion of the squared normalized discriminant. -/
def insertAt (w : W) (T : Words → ℂ) (l : Words) : ℂ :=
  T ((w,4,-2) :: l) - 8 * T ((w,2,-1) :: l) + 16 * T l

theorem word_weight (w : W) (z : W → Pair) (l : Words) (e : ℂ) :
    insertAt w (fun u => word u z * e) l = word l z * (weight (z w) * e) := by
  simp only [insertAt, weight_eq, word, List.map_cons, List.prod_cons]
  ring

theorem weighted_sum (w : W) (hv : ∀ i w, UnitaryLine fun t => v i t w)
    (hp : SeriesIntegrable volume p) (l : Words) :
    insertAt w (fun u => lineSum (fun i t => word u (v i t) * p i t)) l =
      lineSum (fun i t => word l (v i t) * (weight (v i t w) * p i t)) := by
  unfold insertAt
  rw [← lineSum_const_mul, ← lineSum_const_mul,
    ← lineSum_sub (hp.word_mul hv _) ((hp.word_mul hv _).const_mul _),
    ← lineSum_add ((hp.word_mul hv _).sub ((hp.word_mul hv _).const_mul _)) ((hp.word_mul hv _).const_mul _)]
  exact lineSum_congr (ae_of_all _ fun t i => word_weight w (v i t) l (p i t))

private theorem oscillation (hp : SeriesIntegrable volume p) {r : ℝ → ℝ}
    (hr : Tendsto (fun R => -r R / π) atTop (cocompact ℝ)) :
    Tendsto (fun R => lineSum (fun i t => phase (r R) t * p i t)) atTop (𝓝 0) := by
  have h := tendsto_tsum_of_dominated_convergence
    (f := fun R i => 𝓕 (p i) (-r R / π)) (g := fun _ => (0 : ℂ))
    hp.norm_summable (fun i => (Real.zero_at_infty_fourier _).comp hr)
    (Eventually.of_forall fun _ _ => Real.norm_fourier_le_integral_norm _ _)
  rw [tsum_zero] at h
  refine h.congr' (Eventually.of_forall fun R => tsum_congr fun i => ?_)
  rw [Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only
  rw [smul_eq_mul, phase, show -2 * π * t * (-r R / π) = 2 * r R * t by
    field_simp [Real.pi_ne_zero]]

private theorem affine_series (h : ∀ᶠ R in atTop, SeriesIntegrable volume (diagonal a b c d R))
    (hc : SeriesIntegrable volume c) (hd : SeriesIntegrable volume d) :
    SeriesIntegrable volume a ∧ SeriesIntegrable volume b := by
  have hl : ∀ᶠ R : ℝ in atTop, SeriesIntegrable volume fun i t => (R : ℂ) * a i t + b i t := by
    filter_upwards [h] with R hR
    refine ((hR.add (phase_series hd (-R))).sub (phase_series hc R)).congr (ae_of_all _ fun t i => ?_)
    unfold diagonal
    ring
  obtain ⟨R,h₀,h₁⟩ := (hl.and ((tendsto_atTop_add_const_right atTop 1 tendsto_id).eventually hl)).exists
  have ha : SeriesIntegrable volume a := by
    refine (h₁.sub h₀).congr (ae_of_all _ fun t i => ?_)
    simp only [id, Complex.ofReal_add, Complex.ofReal_one]
    ring
  exact ⟨ha, (h₀.sub (ha.const_mul R)).congr (ae_of_all _ fun _ _ => by ring)⟩

private theorem diagonal_limit (ha : SeriesIntegrable volume a) (hb : SeriesIntegrable volume b)
    (hc : SeriesIntegrable volume c) (hd : SeriesIntegrable volume d) :
    Tendsto (fun R : ℝ => lineSum (diagonal a b c d R) - (R : ℂ) * lineSum a)
      atTop (𝓝 (lineSum b)) := by
  have hc' := oscillation hc (r := id) (by
    simp only [id, neg_div]
    exact (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const Real.pi_pos)).mono_right
      atBot_le_cocompact)
  have hd' := oscillation hd (r := fun R => -R) (by
    simp only [neg_neg]
    exact (tendsto_id.atTop_div_const Real.pi_pos).mono_right atTop_le_cocompact)
  have h := (hc'.sub hd').const_add (lineSum b)
  rw [sub_zero, add_zero] at h
  refine h.congr' (Eventually.of_forall fun R => ?_)
  dsimp only
  unfold diagonal
  rw [lineSum_sub (((ha.const_mul _).add hb).add (phase_series hc R)) (phase_series hd (-R)),
    lineSum_add ((ha.const_mul _).add hb) (phase_series hc R), lineSum_add (ha.const_mul _) hb,
    lineSum_const_mul]
  simp only [id]
  ring

private theorem asymptotic (hv : ∀ i w, UnitaryLine fun t => v i t w)
    (h : ∀ᶠ R in atTop, SeriesIntegrable volume (diagonal a b c d R))
    (hc : SeriesIntegrable volume c) (hd : SeriesIntegrable volume d)
    {F : ℝ → Words → ℂ}
    (hf : ∀ l, Tendsto (fun R => lineSum (fun i t => word l (v i t) * diagonal a b c d R i t) -
      F R l) atTop (𝓝 0)) : LineAsymptotic atTop id F := by
  obtain ⟨ha,hb⟩ := affine_series h hc hd
  refine ⟨fun l => lineSum (fun i t => word l (v i t) * b i t),
    ⟨I,v,b,hv,hb.2,hb.norm_summable,fun l => (hb.word_mul hv l).hasSum⟩,fun l => ?_⟩
  have ht := (diagonal_limit (ha.word_mul hv l) (hb.word_mul hv l)
    (hc.word_mul hv l) (hd.word_mul hv l)).sub (hf l)
  rw [sub_zero] at ht
  refine ⟨lineSum (fun i t => word l (v i t) * a i t), ht.congr' (Eventually.of_forall fun R => ?_)⟩
  have he : diagonal (fun i t => word l (v i t) * a i t) (fun i t => word l (v i t) * b i t)
      (fun i t => word l (v i t) * c i t) (fun i t => word l (v i t) * d i t) R =
      fun i t => word l (v i t) * diagonal a b c d R i t := by
    funext i t
    unfold diagonal
    ring
  rw [he]
  simp only [id]
  ring

/-- Insert the discriminant before taking the limit. -/
theorem limit {w : W} {F : ℝ → Words → ℂ} (h : KPWeylLineExpansion w F) :
    LineAsymptotic atTop id (fun R => insertAt w (F R)) := by
  obtain ⟨I,v,s,a,b,c,d,hv,hs,hp,hf⟩ := h
  let P := diagonal a b c d
  let L := fun R l => lineSum (fun i t => word l (v i t) * P R i t)
  change ∀ᶠ R in atTop, SeriesIntegrable volume (P R) at hp
  change ∀ l, Tendsto (fun R => L R l - F R l) atTop (𝓝 0) at hf
  let g := fun (f : I → ℝ → ℂ) i t => weight (v i t w) * f i t
  obtain ⟨hc,hd⟩ := crossed (a := a) (b := b) (c := c) (d := d) (v := v) s w hs hp
  have he (R) : diagonal (g a) (g b) (g c) (g d) R = g (P R) := by
    funext i t
    unfold g P diagonal
    ring
  apply asymptotic (a := g a) (b := g b) hv _ hc hd
  · intro l
    have hlim := ((hf ((w,4,-2) :: l)).sub ((hf ((w,2,-1) :: l)).const_mul 8)).add
      ((hf l).const_mul 16)
    simp only [mul_zero, sub_zero, add_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [hp] with R hR
    rw [he, show lineSum (fun i t => word l (v i t) * g (P R) i t) = insertAt w (L R) l from
      (weighted_sum w hv hR l).symm]
    unfold insertAt
    ring
  · filter_upwards [hp] with R hR
    rw [he]
    exact weight_series hv w hR

end Langlands.KazhdanPatterson.RankTwoMoments.WeylDifference
