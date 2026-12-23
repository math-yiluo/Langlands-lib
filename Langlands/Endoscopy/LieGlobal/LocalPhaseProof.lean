import Langlands.Endoscopy.LieGlobal.LocalPhase

/-! # Local phase integration by quadratic convolution -/

namespace Langlands.Endoscopy.LieGlobal

open MeasureTheory HarmonicAnalysis Theta
open scoped ENNReal

universe u

theorem localPhase : LocalPhaseStatement.{u} := by
  intro X _ _ _ _ _ _ _ _ _ μ _ q hq b
  constructor
  · intro f hf
    have hF : bicharacterFourier μ b f ∈ schwartzBruhatSubmodule X :=
      bicharacterFourier_mem μ hq.isSelfDualBicharacter hf
    have hg : (fun x => f x * (q x)⁻¹) ∈ schwartzBruhatSubmodule X :=
      ⟨hf.1.mul (hq.isLocallyConstant.comp Inv.inv), hf.2.mul_right⟩
    refine ⟨(hF.1.continuous.mul hq.continuous).integrable_of_hasCompactSupport
      hF.2.mul_right, hg.1.continuous.integrable_of_hasCompactSupport hg.2, ?_⟩
    let g := fun x => f (-x) * (q (-x))⁻¹
    have hg' : g ∈ schwartzBruhatSubmodule X :=
      ⟨hg.1.comp_continuous continuous_neg, hg.2.comp_homeomorph (Homeomorph.neg X)⟩
    have hi : (∫ z, g z ∂μ) = ∫ z, f z * (q z)⁻¹ ∂μ :=
      integral_neg_eq_self (fun z => f z * (q z)⁻¹) μ
    have hconv (x : X) :
        (∫ z, g z * q (x - z) ∂μ) = bicharacterFourier μ b f x * q x := by
      rw [bicharacterFourier, ← integral_mul_const, ← integral_neg_eq_self]
      apply integral_congr_ae
      filter_upwards with z
      simp only [g, neg_neg, sub_neg_eq_add, hq.map_add, b]
      field_simp [hq.ne_zero z]
    have he := integral_convolution hq μ hg'
    simp_rw [hconv, hi] at he
    exact he
  · obtain ⟨L, hc, ho, hL⟩ := hq.exists_addSubgroup_eq_one
    refine ⟨L, hc, ho, hL, indicator_one_mem_schwartzBruhatSubmodule L hc ho, ?_⟩
    have hm : 0 < μ.real (L : Set X) := by
      rw [measureReal_def]
      exact ENNReal.toReal_pos (ho.measure_pos μ ⟨0, L.zero_mem⟩).ne' hc.measure_lt_top.ne
    have heq : (fun x => (L : Set X).indicator (fun _ => (1 : ℂ)) x * (q x)⁻¹) =
        (L : Set X).indicator (fun _ => (1 : ℂ)) := by
      funext x
      by_cases hx : x ∈ (L : Set X)
      · simp only [Set.indicator_of_mem hx, hL x hx, inv_one, mul_one]
      · simp only [Set.indicator_of_notMem hx, zero_mul]
    rw [heq, integral_indicator ho.measurableSet, setIntegral_const]
    simpa using hm.ne'

end Langlands.Endoscopy.LieGlobal
