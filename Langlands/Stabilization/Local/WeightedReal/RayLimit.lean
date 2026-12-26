import Langlands.Stabilization.Local.WeightedReal.SeparatingLine
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Passing from the almost everywhere germ to regular rays -/

noncomputable section

open Filter MeasureTheory Real
open scoped Topology

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal.Separation

variable {I : Type} [Fintype I] {S : Finset (I → ℤ)} {s : ℝ}
  {n : ℕ} {J : Submodule ℤ (I → ℤ)}

/-- The exponent of a character is homogeneous of degree one. -/
lemma pairing_smul (s : ℝ) (α : I → ℤ) (r : ℝ) (H : EuclideanSpace ℝ I) :
    pairing s α (r • H) = r * pairing s α H :=
  (rootForm s α).map_smul r H

/-- The exponent of a character is continuous. -/
lemma pairing_continuous (s : ℝ) (α : I → ℤ) : Continuous (pairing s α) :=
  (rootForm s α).continuous_of_finiteDimensional

/-- A point outside every root hyperplane of the finite set `S`. -/
def Regular (s : ℝ) (S : Finset (I → ℤ)) (H : EuclideanSpace ℝ I) : Prop :=
  ∀ α ∈ S, pairing s α H ≠ 0

/-- A logarithmic representative is continuous at every regular point. -/
lemma representative_continuous {v : EuclideanSpace ℝ I → ℂ} (hv : v ∈ representatives s S n J)
    {H : EuclideanSpace ℝ I} (hH : Regular s S H) : ContinuousAt v H := by
  induction hv using Submodule.span_induction with
  | zero => exact continuousAt_const
  | add _ _ _ _ hx hy => exact hx.add hy
  | smul _ _ _ hx => exact continuousAt_const.smul hx
  | mem _ h =>
    obtain ⟨α, ha, _, rfl⟩ := h
    unfold ContinuousAt monomial
    apply tendsto_finsetProd
    intro i _
    have hn : exp (pairing s (α i) H) - exp (-pairing s (α i) H) ≠ 0 := by
      rw [sub_ne_zero, Ne, exp_eq_exp]
      intro he
      exact hH _ (ha.1 i) (by linarith)
    have h := (pairing_continuous s (α i)).continuousAt (x := H)
    exact Complex.continuous_ofReal.continuousAt.comp
      ((h.rexp.sub h.neg.rexp).abs.log (abs_pos.mpr hn).ne')

private lemma domain_nhds {C : ℝ} {H : EuclideanSpace ℝ I} (h : H ∈ domain s S C) :
    ∀ᶠ Y in 𝓝 H, Y ∈ domain s S C := by
  apply (eventually_all_finset S).mpr
  intro α ha
  apply ContinuousAt.eventually_lt _ _ (h α ha)
  · exact continuousAt_const.mul continuousAt_id.norm
  · exact (((pairing_continuous s α).continuousAt.rexp).sub continuousAt_const).abs

private lemma domain_regular {C : ℝ} (hc : 0 < C) {H : EuclideanSpace ℝ I}
    (h : H ∈ domain s S C) : Regular s S H := by
  intro α ha he
  have hp := h α ha
  simp [he] at hp
  exact (not_lt.mpr (mul_nonneg hc.le (norm_nonneg H))) hp

private lemma transfer_bound {u v : EuclideanSpace ℝ I → ℂ} (hv : v ∈ representatives s S n J)
    (he : germ I v = germ I u) {C B r : ℝ} (hc : 0 < C) (hr : 0 < r) {z : ℂ}
    (h : ∀ᶠ H in 𝓝[domain s S C] (0 : EuclideanSpace ℝ I), ‖u H - z‖ ≤ B * ‖H‖ ^ r) :
    ∀ᶠ H in 𝓝[domain s S C] (0 : EuclideanSpace ℝ I), ‖v H - z‖ ≤ B * ‖H‖ ^ r := by
  have hev : ∀ᶠ Y in 𝓝 (0 : EuclideanSpace ℝ I) ⊓ ae volume, v Y = u Y := Germ.coe_eq.mp he
  obtain ⟨U, hu, T, ht, hvt⟩ := eventually_inf.mp hev
  rw [eventually_nhdsWithin_iff] at h ⊢
  filter_upwards [h.eventually_nhds, eventually_eventually_nhds.mpr
    (show ∀ᶠ Y in 𝓝 (0 : EuclideanSpace ℝ I), Y ∈ U from hu)] with H hb hu' hd
  by_contra! hl
  have h1 : ContinuousAt (fun Y : EuclideanSpace ℝ I => B * ‖Y‖ ^ r) H :=
    continuousAt_const.mul (continuousAt_id.norm.rpow_const (Or.inr hr.le))
  have h2 : ContinuousAt (fun Y => ‖v Y - z‖) H :=
    ((representative_continuous hv (domain_regular hc hd)).sub continuousAt_const).norm
  have hx : Tᶜ ∈ 𝓝 H := by
    filter_upwards [hb, hu', domain_nhds hd, h1.eventually_lt h2 hl] with Y hb' hy hd' hl' hyt
    exact hl'.not_ge (by rw [hvt Y ⟨hy, hyt⟩]; exact hb' hd')
  exact (Measure.measure_pos_of_mem_nhds volume hx).ne' (mem_ae_iff.mp ht)

/-- Every regular ray eventually enters a domain with some positive constant. -/
lemma ray_domain {H : EuclideanSpace ℝ I} (hH : Regular s S H) :
    ∃ C : ℝ, 0 < C ∧ Tendsto (fun t : ℝ => exp (-t) • H) atTop
      (𝓝[domain s S C] (0 : EuclideanSpace ℝ I)) := by
  have he : ∀ᶠ C in 𝓝[>] (0 : ℝ), ∀ α ∈ S, C * ‖H‖ < |pairing s α H| / 2 := by
    apply (eventually_all_finset S).mpr
    intro α ha
    apply Eventually.filter_mono nhdsWithin_le_nhds
    exact (continuousAt_id.mul continuousAt_const).eventually_lt continuousAt_const
      (by simpa using half_pos (abs_pos.mpr (hH α ha)))
  obtain ⟨C, hC, hc⟩ := (he.and (show ∀ᶠ c in 𝓝[>] (0 : ℝ), 0 < c from self_mem_nhdsWithin)).exists
  refine ⟨C, hc, tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩⟩
  · simpa using tendsto_exp_neg_atTop_nhds_zero.smul_const H
  · apply (eventually_all_finset S).mpr
    intro α ha
    let a := pairing s α H
    have hlim : Tendsto (fun t : ℝ => |exp (-t) * a|) atTop (𝓝 0) := by
      simpa using (tendsto_exp_neg_atTop_nhds_zero.mul_const a).abs
    filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2))] with t ht
    rw [pairing_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    have hlow : C * (exp (-t) * ‖H‖) < |exp (-t) * a| / 2 := by
      rw [abs_mul, abs_of_pos (exp_pos _), mul_left_comm, mul_div_assoc]
      exact mul_lt_mul_of_pos_left (hC α ha) (exp_pos _)
    refine hlow.trans_le ?_
    let x := exp (-t) * a
    have hsmall : |x| < 1/2 := ht
    have hbound := abs_exp_sub_one_sub_id_le (show |x| ≤ 1 by linarith)
    have htri : |x| ≤ |exp x - 1| + |exp x - 1 - x| := by
      simpa using abs_sub (exp x - 1) (exp x - 1 - x)
    change |x| / 2 ≤ |exp x - 1|
    nlinarith [sq_abs x, mul_le_mul_of_nonneg_right hsmall.le (abs_nonneg x)]

/-- A logarithmic representative of a germ equivalent to `z` tends to `z`
along every regular ray `exp (-t) • H`. -/
theorem ray_limit {u v : EuclideanSpace ℝ I → ℂ} (hv : v ∈ representatives s S n J)
    (he : germ I v = germ I u) {z : ℂ} (h : EquivalentToConstant s S u z)
    {H : EuclideanSpace ℝ I} (hH : Regular s S H) :
    Tendsto (fun t : ℝ => v (exp (-t) • H)) atTop (𝓝 z) := by
  obtain ⟨C, hc, hC⟩ := ray_domain hH
  obtain ⟨r, hr, hb⟩ := h
  obtain ⟨B, _, hB⟩ := hb C hc
  have hlim : Tendsto (fun t : ℝ => ‖exp (-t) • H‖) atTop (𝓝 0) := by
    simpa using (hC.mono_right nhdsWithin_le_nhds).norm
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hl := (hlim.rpow_const_nhds_zero hr).const_mul B
  rw [mul_zero] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (Eventually.of_forall fun _ => norm_nonneg _) (hC.eventually (transfer_bound hv he hc hr hB))

end Langlands.Stabilization.Local.WeightedReal.Separation
