import Langlands.Representation.RealReductive.UnitaryRankOneSheetProfile
import Mathlib.Analysis.Calculus.LHopital

/-!
# First derivative on the two elliptic sheets

The signed frequency times the normalized integral has the same limiting
first derivative through either sheet whenever the separate derivative
limits exist.
-/

open Filter Function Langlands.Shimura.KottwitzReal Set Topology
open scoped NNReal Real

namespace Langlands.RealReductive

noncomputable section

local notation "V" => ℝ × ℂ

/-- Multiply the normalized elliptic integral by its signed axial frequency. -/
def unitaryRankOneWeightedElliptic (f : V → ℂ) (t : ℝ) : ℂ :=
  t • rankOneNormalizedOrbitIntegral 1 (t, 0) f

private theorem eq_of_hasDerivWithinAt_of_tendsto_derivatives {g d : ℝ → ℂ} {a c : ℂ}
    (h₀ : HasDerivWithinAt g a (Ici 0) 0)
    (hd : ∀ᶠ t in 𝓝[>] (0 : ℝ), HasDerivAt g (d t) t)
    (hc : Tendsto d (𝓝[>] (0 : ℝ)) (𝓝 c)) : a = c := by
  have h (e : ℂ →L[ℝ] ℝ) : e a = e c := by
    have he := e.hasFDerivAt.comp_hasDerivWithinAt 0 h₀
    rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left] at he
    change Tendsto (fun x => slope (e ∘ g) 0 x) (𝓝[>] (0 : ℝ)) (𝓝 (e a)) at he
    simp only [slope_def_field, Function.comp_apply, sub_zero] at he
    have hd' : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        HasDerivAt (fun x => e (g x) - e (g 0)) (e (d t)) t :=
      hd.mono fun t ht => (e.hasFDerivAt.comp_hasDerivAt t ht).sub_const _
    have hg : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (g 0)) :=
      h₀.continuousWithinAt.tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
    have hcomp : Tendsto (fun x => e (g x)) (𝓝[>] (0 : ℝ)) (𝓝 (e (g 0))) :=
      (e.continuous.tendsto _).comp hg
    have hconst : Tendsto (fun _ : ℝ => e (g 0)) (𝓝[>] (0 : ℝ)) (𝓝 (e (g 0))) :=
      tendsto_const_nhds
    have hcont : Tendsto (fun x => e (g x) - e (g 0)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [sub_self] using hcomp.sub hconst
    have hcomp' : Tendsto (fun x => e (d x)) (𝓝[>] (0 : ℝ)) (𝓝 (e c)) :=
      (e.continuous.tendsto _).comp hc
    have hc' : Tendsto (fun x => e (d x) / 1) (𝓝[>] (0 : ℝ)) (𝓝 (e c)) := by
      simpa only [div_one] using hcomp'
    have hsl := HasDerivAt.lhopital_zero_nhdsGT hd'
      (Eventually.of_forall hasDerivAt_id) (Eventually.of_forall fun _ => one_ne_zero)
      hcont (tendsto_id.mono_left nhdsWithin_le_nhds) hc'
    apply tendsto_nhds_unique he
    exact hsl
  exact Complex.ext (h Complex.reCLM) (h Complex.imCLM)

private theorem tendsto_rankOne_derivatives_right {f : V → ℂ} {K : ℝ≥0}
    (hf : LipschitzWith K f) {R : ℝ} (hR : 0 < R)
    (hcut : ∀ p : V, R < p.1 → f p = 0) {d : ℝ → ℂ}
    (hd : ∀ᶠ t in 𝓝[>] (0 : ℝ), HasDerivAt (unitaryRankOneWeightedElliptic f) (d t) t)
    (hlim : ∃ c, Tendsto d (𝓝[>] (0 : ℝ)) (𝓝 c)) :
    Tendsto d (𝓝[>] (0 : ℝ)) (𝓝 ((-π : ℝ) • f (0, 0))) := by
  obtain ⟨c, hc⟩ := hlim
  have hprofile : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      HasDerivAt (unitaryRankOneSheetProfile R f) (d t) t := by
    filter_upwards [hd, Ioo_mem_nhdsGT hR] with t hdt ht
    apply hdt.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact (smul_rankOneNormalizedOrbitIntegral_eq_sheetProfile hs.1 hs.2.le
      hf.continuous hcut).symm
  rwa [eq_of_hasDerivWithinAt_of_tendsto_derivatives
    (hasDerivWithinAt_unitaryRankOneSheetProfile hR hf) hprofile hc]

/-- For a Lipschitz test with a bounded axial support, the derivative of the
signed weighted elliptic integral tends to `-π • f (0, 0)` from both sides,
provided the derivatives exist near zero and have finite one-sided limits. -/
theorem tendsto_unitaryRankOneWeightedElliptic_derivatives {f : V → ℂ} {K : ℝ≥0}
    (hf : LipschitzWith K f) {R : ℝ} (hR : 0 < R)
    (hcut : ∀ p : V, R < |p.1| → f p = 0) {d : ℝ → ℂ}
    (hd : ∀ᶠ t in 𝓝[≠] (0 : ℝ), HasDerivAt (unitaryRankOneWeightedElliptic f) (d t) t)
    (hleft : ∃ c, Tendsto d (𝓝[<] (0 : ℝ)) (𝓝 c))
    (hright : ∃ c, Tendsto d (𝓝[>] (0 : ℝ)) (𝓝 c)) :
    Tendsto d (𝓝[≠] (0 : ℝ)) (𝓝 ((-π : ℝ) • f (0, 0))) := by
  rw [← Iio_union_Ioi, nhdsWithin_union, eventually_sup] at hd
  rw [← Iio_union_Ioi, nhdsWithin_union, tendsto_sup]
  refine ⟨?_, tendsto_rankOne_derivatives_right hf hR
    (fun p hp => hcut p (hp.trans_le (le_abs_self _))) hd.2 hright⟩
  let f' (p : V) := f (-p.1, p.2)
  have hf' : LipschitzWith K f' := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro p q
    simpa only [f', Prod.dist_eq, dist_neg_neg] using hf.dist_le_mul (-p.1, p.2) (-q.1, q.2)
  have hneg : Tendsto (fun t : ℝ => -t) (𝓝[>] (0 : ℝ)) (𝓝[<] (0 : ℝ)) := by
    simpa only [neg_zero] using (tendsto_neg_nhdsGT_neg (a := (0 : ℝ)))
  have hd' : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      HasDerivAt (unitaryRankOneWeightedElliptic f') (d (-t)) t := by
    filter_upwards [hneg.eventually hd.1, eventually_mem_nhdsWithin] with t ht ht₀
    have ht' : HasDerivAt (fun s => -unitaryRankOneWeightedElliptic f (-s)) (d (-t)) t := by
      have h := (ht.scomp t ((hasDerivAt_id t).neg)).neg
      change HasDerivAt (fun s => -unitaryRankOneWeightedElliptic f (-s))
        (-((-1 : ℝ) • d (-t))) t at h
      simpa only [neg_smul, one_smul, neg_neg] using h
    apply ht'.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioi.mem_nhds ht₀] with s hs
    have h := rankOneNormalizedOrbitIntegral_neg_axis hs f
    simp only [unitaryRankOneWeightedElliptic, h, neg_smul, neg_neg, f']
  obtain ⟨c, hc⟩ := hleft
  have hright' := tendsto_rankOne_derivatives_right hf' hR
    (fun p hp => hcut (-p.1, p.2) (by simpa only [abs_neg] using hp.trans_le (le_abs_self _)))
      hd' ⟨c, hc.comp hneg⟩
  have hneg' : Tendsto (fun t : ℝ => -t) (𝓝[<] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    simpa only [neg_zero] using (tendsto_neg_nhdsLT_neg (a := (0 : ℝ)))
  simpa only [Function.comp_def, neg_neg, f', neg_zero] using hright'.comp hneg'

end

end Langlands.RealReductive
