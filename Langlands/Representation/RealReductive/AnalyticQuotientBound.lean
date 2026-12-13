import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.Basic

/-! # A local lower bound for finite-dimensional analytic numerators -/

noncomputable section

set_option autoImplicit false
open Filter Set NormedSpace
open scoped Topology
namespace Langlands.RealReductive

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem exists_rotation_pos {z : ℂ} (hz : z ≠ 0) :
    ∃ c : ℂ, ‖c‖ ≤ 1 ∧ 0 < (c * z).re := by
  refine ⟨z⁻¹ / (↑‖z⁻¹‖ : ℂ), ?_, ?_⟩
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr (inv_ne_zero hz))]
  · rw [div_mul_eq_mul_div, inv_mul_cancel₀ hz, ← Complex.ofReal_one, ← Complex.ofReal_div,
      Complex.ofReal_re]
    exact div_pos one_pos (norm_pos_iff.mpr (inv_ne_zero hz))

private theorem exists_normalized_limit {S : Submodule ℂ (E → ℂ)} [FiniteDimensional ℂ S]
    (ha : ∀ f ∈ S, AnalyticOnNhd ℝ f univ) (F : Ultrafilter ι) (f : ι → S)
    (hf : ∀ n, f n ≠ 0) :
    ∃ (g : S) (r : ι → ℝ), g ≠ 0 ∧ (∀ n, 0 < r n) ∧ ∀ x : E,
      Tendsto (fun p : ι × E => (f p.1 : E → ℂ) p.2 / (r p.1 : ℂ))
        ((F : Filter ι) ×ˢ 𝓝 x) (𝓝 ((g : E → ℂ) x)) := by
  let B := Module.finBasis ℂ S
  let V := Fin (Module.finrank ℂ S) → ℂ
  let v : ι → V := fun n => B.equivFun (f n)
  have hv (n : ι) : v n ≠ 0 := (map_ne_zero_iff B.equivFun B.equivFun.injective).mpr (hf n)
  let w := fun n => normalize (v n)
  have hw (n : ι) : w n ∈ Metric.sphere (0 : V) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    exact norm_normalize_eq_one_iff.mpr (hv n)
  obtain ⟨u,hu,ht⟩ := (isCompact_sphere (0 : V) 1).ultrafilter_le_nhds' (F.map w)
    (show ∀ᶠ n in (F : Filter ι), _ from Eventually.of_forall hw)
  refine ⟨B.equivFun.symm u, fun n => ‖v n‖, ?_, fun n => norm_pos_iff.mpr (hv n), ?_⟩
  · rw [map_ne_zero_iff _ B.equivFun.symm.injective]
    intro h
    simp [h] at hu
  intro x
  let ev : V × E → ℂ := fun p => (B.equivFun.symm p.1 : E → ℂ) p.2
  have hc : Continuous ev := by
    have he : ev = fun p => ∑ i, p.1 i * (B i : E → ℂ) p.2 := by
      ext p : 1
      simp only [ev, Module.Basis.equivFun_symm_apply, Submodule.coe_sum, Submodule.coe_smul_of_tower,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [he]
    exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_fst).mul
      ((ha _ (B i).property).continuous.comp continuous_snd)
  have hw' : Tendsto w (F : Filter ι) (𝓝 u) := ht
  have hwx : Tendsto (fun p : ι × E => (w p.1,p.2)) ((F : Filter ι) ×ˢ 𝓝 x) (𝓝 (u,x)) :=
    (hw'.comp tendsto_fst).prodMk_nhds tendsto_snd
  have he := (hc.tendsto (u,x)).comp hwx
  refine he.congr' (Eventually.of_forall fun p => ?_)
  change (B.equivFun.symm (w p.1) : E → ℂ) p.2 = _
  have hew : w p.1 = (↑‖v p.1‖ : ℂ)⁻¹ • B.equivFun (f p.1) := by
    rw [← Complex.ofReal_inv, Complex.coe_smul]
    rfl
  rw [hew, map_smul, LinearEquiv.symm_apply_apply, Submodule.coe_smul_of_tower,
    Pi.smul_apply, smul_eq_mul]
  exact (div_eq_inv_mul _ _).symm

/-- A nonzero family of analytic numerators in a fixed finite dimensional space
admits a common local lower bound relative to the value at zero, after a rotation,
where the denominators have nonzero joint limits. -/
theorem exists_analytic_quotient_lower_bound
    {S : Submodule ℂ (E → ℂ)} [FiniteDimensional ℂ S]
    (ha : ∀ f ∈ S, AnalyticOnNhd ℝ f univ) (F : Ultrafilter ι) (f : ι → S)
    (hf : ∀ n, f n ≠ 0) {U : Set E} (hU : IsOpen U) (hne : U.Nonempty)
    (D : E → ι → E → ℂ) (hD : ∀ x ∈ U, ∃ d : ℂ, d ≠ 0 ∧
      Tendsto (fun p : ι × E => D x p.1 p.2) ((F : Filter ι) ×ˢ 𝓝 x) (𝓝 d)) :
    ∃ x ∈ U, ∃ c : ℂ, ‖c‖ ≤ 1 ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ᶠ p : ι × E in (F : Filter ι) ×ˢ 𝓝 x,
        ε * ‖(f p.1 : E → ℂ) 0‖ ≤ (c * ((f p.1 : E → ℂ) p.2 / D x p.1 p.2)).re := by
  obtain ⟨g,r,hg,hr,ht⟩ := exists_normalized_limit ha F f hf
  obtain ⟨x,hx,hgx⟩ : ∃ x ∈ U, (g : E → ℂ) x ≠ 0 := by
    by_contra! h
    obtain ⟨x,hx⟩ := hne
    apply hg
    apply Subtype.ext
    exact (ha _ g.property).eq_of_eventuallyEq analyticOnNhd_const
      (show (g : E → ℂ) =ᶠ[𝓝 x] fun _ => 0 from Eventually.mono (hU.mem_nhds hx) h)
  obtain ⟨d,hd,hdt⟩ := hD x hx
  obtain ⟨c,hc,hpos⟩ := exists_rotation_pos (div_ne_zero hgx hd)
  let q := (c * ((g : E → ℂ) x / d)).re
  let ε := q / (‖(g : E → ℂ) 0‖ + 1)
  have he : 0 < ε := div_pos hpos (by positivity)
  have hlt : ε * ‖(g : E → ℂ) 0‖ < q := by
    have heq : ε * (‖(g : E → ℂ) 0‖ + 1) = q := div_mul_cancel₀ _ (by positivity)
    linarith
  refine ⟨x,hx,c,hc,ε,he,?_⟩
  have ht0 : Tendsto (fun p : ι × E => ε * ‖(f p.1 : E → ℂ) 0 / ↑(r p.1)‖)
      ((F : Filter ι) ×ˢ 𝓝 x) (𝓝 (ε * ‖(g : E → ℂ) 0‖)) := by
    have hm : Tendsto (fun p : ι × E => (p.1, (0 : E))) ((F : Filter ι) ×ˢ 𝓝 x)
        ((F : Filter ι) ×ˢ 𝓝 (0 : E)) := tendsto_fst.prodMk tendsto_const_nhds
    exact ((ht 0).comp hm).norm.const_mul ε
  have htq := Complex.continuous_re.continuousAt.tendsto.comp (((ht x).div hdt hd).const_mul c)
  filter_upwards [ht0.eventually_lt htq hlt] with p hp
  change ε * ‖(f p.1 : E → ℂ) 0 / (r p.1 : ℂ)‖ <
    (c * (((f p.1 : E → ℂ) p.2 / (r p.1 : ℂ)) / D x p.1 p.2)).re at hp
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hr _).le, ← mul_div_assoc,
    div_right_comm, ← mul_div_assoc, Complex.div_ofReal_re] at hp
  exact ((div_lt_div_iff_of_pos_right (hr _)).mp hp).le

end Langlands.RealReductive
