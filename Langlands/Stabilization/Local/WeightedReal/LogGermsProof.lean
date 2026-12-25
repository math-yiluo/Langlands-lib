import Langlands.Stabilization.Local.WeightedReal.LogGerms
import Mathlib.Analysis.Asymptotics.Ring

/-! # Weak decay after multiplication by logarithmic germs -/

noncomputable section

open Filter Asymptotics
open scoped Topology

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal.LogGerms

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a : Submodule ℝ E}

private theorem exp_difference_bound (x : ℝ) : |x| ≤ |Real.exp x - Real.exp (-x)| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    exact le_trans (by linarith [Real.add_one_le_exp x, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)])
      (le_abs_self _)
  · rw [abs_of_nonpos hx, abs_sub_comm]
    exact le_trans (by linarith [Real.add_one_le_exp (-x), Real.exp_le_one_iff.mpr hx])
      (le_abs_self _)

/-- On each adequate domain a logarithmic factor grows more slowly than any
negative power of the norm. -/
theorem factor_bound (α : projectedForms R a) (r : {x : ℝ // x ≠ 0}) {c t : ℝ}
    (hc : 0 < c) (ht : t < 0) :
    factor R a α r =O[approach R a c] fun H => ‖H.val‖ ^ t := by
  let x := fun H : regular R a => r.val * α.val H.val
  let y := fun H => |Real.exp (x H) - Real.exp (-(x H))|
  have h0 (H : regular R a) : 0 < ‖H.val‖ := by
    apply norm_pos_iff.mpr
    intro he
    exact H.property _ α.property (by rw [he, map_zero])
  have hy (H : regular R a) : 0 < y H :=
    (abs_pos.mpr (mul_ne_zero r.property (H.property _ α.property))).trans_le (exp_difference_bound _)
  have hh : Tendsto (fun H : regular R a => H.val) (approach R a c) (𝓝 (0 : a)) :=
    tendsto_comap.mono_right nhdsWithin_le_nhds
  have hx : Tendsto x (approach R a c) (𝓝 0) := by
    simpa only [x, Function.comp_apply, map_zero, mul_zero] using
      (tendsto_const_nhds (x := r.val)).mul ((α.val.continuous.tendsto 0).comp hh)
  have hty : Tendsto y (approach R a c) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hy⟩
    simpa only [neg_zero, sub_self, abs_zero] using (hx.rexp.sub hx.neg.rexp).abs
  have hlog : (fun H => Real.log (y H)) =O[approach R a c] fun H => y H ^ t :=
    (isLittleO_log_rpow_nhdsGT_zero ht).isBigO.comp_tendsto hty
  have hfac : factor R a α r =O[approach R a c] fun H => y H ^ t := by
    rw [← isBigO_norm_left]
    simpa only [factor, Complex.norm_real, y, x] using hlog.norm_left
  apply hfac.trans
  apply IsBigO.of_bound ((|r.val| * c) ^ t)
  have hcone : ∀ᶠ H in approach R a c, H.val ∈ cone R a c :=
    tendsto_comap.eventually self_mem_nhdsWithin
  filter_upwards [hcone] with H hH
  have hp := abs_pos.mpr r.property
  have hle : |r.val| * c * ‖H.val‖ ≤ y H := by
    apply le_trans _ (exp_difference_bound (x H))
    rw [show x H = r.val * α.val H.val from rfl, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hH _ α.property).le hp.le
  simp only [Real.norm_of_nonneg (Real.rpow_nonneg (hy H).le t),
    Real.norm_of_nonneg (Real.rpow_nonneg (h0 H).le t)]
  rw [← Real.mul_rpow (mul_pos hp hc).le (h0 H).le]
  exact Real.rpow_le_rpow_of_nonpos (mul_pos (mul_pos hp hc) (h0 H)) hle ht.le

theorem WeaklyZero.mul_factor {u : regular R a → ℂ} (hu : WeaklyZero R a u)
    (α : projectedForms R a) (r : {x : ℝ // x ≠ 0}) :
    WeaklyZero R a (u * factor R a α r) := by
  obtain ⟨s, hs, h⟩ := hu
  refine ⟨s/2, half_pos hs, fun c hc => ?_⟩
  have ht : s/2 - s < 0 := sub_neg.mpr (half_lt_self hs)
  apply ((h c hc).mul (factor_bound α r hc ht)).trans_le
  intro H
  have h0 := norm_nonneg H.val
  simp only [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg h0 s)
    (Real.rpow_nonneg h0 (s/2 - s))), Real.norm_of_nonneg (Real.rpow_nonneg h0 (s/2))]
  simpa only [add_sub_cancel] using Real.le_rpow_add h0 s (s/2 - s)

private theorem lower_bound_exponent {u : regular R a → ℂ} {c s t : ℝ}
    (h : u =O[approach R a c] fun H => ‖H.val‖ ^ s) (ht : 0 < t) (hst : t ≤ s) :
    u =O[approach R a c] fun H => ‖H.val‖ ^ t := by
  have hh : Tendsto (fun H : regular R a => H.val) (approach R a c) (𝓝 (0 : a)) :=
    tendsto_comap.mono_right nhdsWithin_le_nhds
  apply h.trans
  apply IsBigO.of_bound'
  filter_upwards [hh (Metric.ball_mem_nhds (0 : a) one_pos)] with H hH
  have h1 : ‖H.val‖ ≤ 1 := le_of_lt (by simpa only [Set.mem_preimage, Metric.mem_ball, dist_zero_right] using hH)
  simp only [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) h1 ht.le hst

theorem WeaklyZero.add {u v : regular R a → ℂ} (hu : WeaklyZero R a u) (hv : WeaklyZero R a v) :
    WeaklyZero R a (u + v) := by
  obtain ⟨s, hs, hu⟩ := hu
  obtain ⟨t, ht, hv⟩ := hv
  have hst := lt_min hs ht
  refine ⟨min s t, hst, fun c hc => ?_⟩
  exact (lower_bound_exponent (hu c hc) hst (min_le_left _ _)).add
    (lower_bound_exponent (hv c hc) hst (min_le_right _ _))

/-- The final observation of MW V.6.1. -/
theorem logProduct {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (R : Finset E) (a : Submodule ℝ E) : LogProductStatement R a := by
  rintro u ⟨v, hv⟩ hu
  change WeaklyZero R a (u * v)
  change v ∈ Algebra.adjoin ℂ {w | ∃ α r, w = factor R a α r} at hv
  induction hv using Algebra.adjoin_induction generalizing u with
  | mem v h =>
    obtain ⟨α, r, rfl⟩ := h
    exact hu.mul_factor α r
  | algebraMap z =>
    obtain ⟨s, hs, h⟩ := hu
    rw [mul_comm]
    exact ⟨s, hs, fun c hc => (h c hc).const_smul_left z⟩
  | add f g _ _ hf hg =>
    rw [mul_add]
    exact (hf u hu).add (hg u hu)
  | mul f g _ _ hf hg =>
    rw [← mul_assoc]
    exact hg _ (hf u hu)

end Langlands.Stabilization.Local.WeightedReal.LogGerms
