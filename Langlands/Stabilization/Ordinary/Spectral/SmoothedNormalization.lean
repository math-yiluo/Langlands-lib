import Langlands.Analysis.Local.QuotientPositiveLifting
import Langlands.Stabilization.Ordinary.Spectral.CompactReproduction

/-! Compact normalization compatible with smoothing on the right. -/

noncomputable section

open MeasureTheory Set Langlands.QuotientIntegration
open scoped CompactlySupported Pointwise

namespace Langlands.Stabilization.Ordinary.Spectral.CompactReproduction

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (dg : Measure G) [IsFiniteMeasureOnCompacts dg]

/-- Average a compact cutoff on the ambient group against a right smoothing kernel. -/
def smoothCutoff (h b : C_c(G, ℝ)) (x : G) : ℝ :=
  ∫ t, h t * b (x * t) ∂dg

omit [T2Space G] [LocallyCompactSpace G] [BorelSpace G] [IsFiniteMeasureOnCompacts dg] in
theorem cutoff_support (h b : C_c(G, ℝ)) : HasCompactSupport (smoothCutoff dg h b) := by
  apply HasCompactSupport.intro (b.hasCompactSupport.mul h.hasCompactSupport.inv)
  intro x hx
  apply integral_eq_zero_of_ae
  filter_upwards with t
  by_contra hn
  obtain ⟨ht, hxt⟩ := mul_ne_zero_iff.mp hn
  exact hx ⟨_,subset_tsupport b hxt,_,Set.inv_mem_inv.mpr (subset_tsupport h ht),
    mul_inv_cancel_right x t⟩

variable {Z : Subgroup G} (hz : IsClosed (Z : Set G)) (dz : Measure Z) [dz.IsHaarMeasure]

omit [T2Space G] in
include hz in
theorem average_cutoff (h b : C_c(G, ℝ)) (x : G) :
    (∫ z : Z, smoothCutoff dg h b (z.val * x) ∂dz) =
      ∫ t, h t * (∫ z : Z, b (z.val * (x * t)) ∂dz) ∂dg := by
  have : LocallyCompactSpace Z := hz.locallyCompactSpace
  let F (z : Z) (t : G) := h t * b (z.val * (x * t))
  have hc : Continuous (Function.uncurry F) :=
    (h.continuous.comp continuous_snd).mul (b.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).mul (continuous_const.mul continuous_snd)))
  let T := (fun t => x * t) '' tsupport h
  have ht : IsCompact T := h.hasCompactSupport.image (continuous_const.mul continuous_id)
  let S := (Subtype.val : Z → G) ⁻¹' (tsupport b * T⁻¹)
  have hs : IsCompact S :=
    hz.isClosedEmbedding_subtypeVal.isCompact_preimage (b.hasCompactSupport.mul ht.inv)
  have hf : HasCompactSupport (Function.uncurry F) := by
    apply HasCompactSupport.intro (hs.prod h.hasCompactSupport)
    rintro ⟨z,t⟩ ho
    by_contra hn
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp (show h t * b (z.val * (x * t)) ≠ 0 from hn)
    have hm := subset_tsupport h h₁
    exact ho ⟨⟨_,subset_tsupport b h₂,(x * t)⁻¹,Set.inv_mem_inv.mpr ⟨t,hm,rfl⟩,
      mul_inv_cancel_right _ _⟩,hm⟩
  calc
    _ = ∫ z, ∫ t, F z t ∂dg ∂dz := by simp only [smoothCutoff, F, mul_assoc]
    _ = ∫ t, ∫ z, F z t ∂dz ∂dg := integral_integral_swap_of_hasCompactSupport hc hf
    _ = _ := by simp only [F, integral_const_mul]

include hz in
/-- Normalize on the image of `C * tsupport h` before smoothing. The resulting
cutoff has mass one along every left fibre through `C`. -/
theorem exists_cutoff [dz.Regular] [dz.IsMulRightInvariant]
    (h : C_c(G, ℝ)) (hpos : ∀ x, 0 ≤ h x) (hunit : (∫ x, h x ∂dg) = 1)
    {C : Set G} (hc : IsCompact C) :
    ∃ b : C_c(G, ℝ), (∀ x, 0 ≤ smoothCutoff dg h b x) ∧
      ∀ x ∈ (Z : Set G) * C, (∫ z : Z, smoothCutoff dg h b (z.val * x) ∂dz) = 1 := by
  let q : G → LeftQuotient Z := Quotient.mk (QuotientGroup.rightRel Z)
  have hq : Continuous q := continuous_quotient_mk'
  obtain ⟨b, hb, he⟩ := realQuotientCompactNormalization Z hz dz
    (q '' (C * tsupport h)) ((hc.mul h.hasCompactSupport).image hq)
  refine ⟨b, fun x => integral_nonneg fun t => mul_nonneg (hpos t) (hb _), ?_⟩
  rintro _ ⟨z,hz',y,hy,rfl⟩
  rw [average_cutoff dg hz dz, ← hunit]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : h t = 0
  · rw [ht, zero_mul]
  have hm : q (z * y * t) ∈ q '' (C * tsupport h) := by
    refine ⟨y * t, ⟨y,hy,t,subset_tsupport h ht,rfl⟩, ?_⟩
    rw [mul_assoc]
    apply Quotient.sound
    apply QuotientGroup.rightRel_apply.mpr
    rw [mul_inv_cancel_right]
    exact hz'
  rw [he _ hm, mul_one]

end Langlands.Stabilization.Ordinary.Spectral.CompactReproduction
