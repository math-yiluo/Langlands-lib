import Langlands.Analysis.CompactGroupAverage
import Langlands.Analysis.CompactSubgroupAverageDuality
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Testing locally integrable functions with compact averages -/

noncomputable section

open Function MeasureTheory Set
open scoped Pointwise

set_option autoImplicit false

namespace Langlands.Analysis.CompactAverage

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {K : Subgroup G} [CompactSpace K] (μ : Measure G) [SFinite μ]
  (ν : Measure K) [IsFiniteMeasure ν]

/-- The pairing with `Φ` after left translating `ψ` by `k`. -/
def leftTranslatePairing (ψ Φ : G → ℂ) (k : K) : ℂ :=
  ∫ g, ψ ((k : G)⁻¹ * g) * Φ g ∂μ

/-- Pairing compact translates of one test with a locally integrable function
is continuous in the compact parameter and factors the averaged pairing. -/
private theorem exists_leftTranslatePairing {ψ Φ : G → ℂ}
    (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (hΦ : LocallyIntegrable Φ μ) :
    ∃ d : C(K, ℂ), d 1 = (∫ g, ψ g * Φ g ∂μ) ∧
      ∀ a : C(K, ℂ), (∫ g, weightedAverage ν a ψ g * Φ g ∂μ) =
        ∫ k, a k * d k ∂ν := by
  let S : Set G := (K : Set G) * tsupport ψ
  have hS : IsCompact S := (isCompact_subgroup (C := K)).mul hc
  let u := S.indicator Φ
  have hu : Integrable u μ :=
    (integrable_indicator_iff hS.measurableSet).mpr (hΦ.integrableOn_isCompact hS)
  let F (g : G) (k : K) := ψ ((k : G)⁻¹ * g)
  have hF : Continuous (uncurry F) :=
    hψ.comp ((continuous_subtype_val.comp continuous_snd).inv.mul continuous_fst)
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuous hψ
  have hcut (g : G) (k : K) : F g k * Φ g = F g k * u g := by
    by_cases hg : g ∈ S
    · rw [show u g = Φ g from indicator_of_mem hg _]
    · have hzero : F g k = 0 := by
        change ψ ((k : G)⁻¹ * g) = 0
        apply image_eq_zero_of_notMem_tsupport
        intro hx
        exact hg ⟨k, k.property, _, hx, mul_inv_cancel_left _ _⟩
      simp [hzero]
  have hpair (k : K) : leftTranslatePairing μ ψ Φ k = ∫ g, F g k * u g ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun g => hcut g k)
  let : SecondCountableTopology K := TopologicalSpace.Subtype.secondCountableTopology (K : Set G)
  let d : C(K, ℂ) := ⟨leftTranslatePairing μ ψ Φ, by
    rw [funext hpair]
    refine continuous_of_dominated (bound := fun g => B * ‖u g‖)
      (fun k => ((hF.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable).mul
        hu.aestronglyMeasurable) ?_ (hu.norm.const_mul B) ?_
    · intro k
      exact Filter.Eventually.of_forall fun g => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)
    · exact Filter.Eventually.of_forall fun g =>
        (hF.comp (continuous_const.prodMk continuous_id)).mul continuous_const⟩
  refine ⟨d, ?_, ?_⟩
  · simp only [d, ContinuousMap.coe_mk, leftTranslatePairing, Subgroup.coe_one, inv_one, one_mul]
  · intro a
    have hint : Integrable (uncurry fun g k => a k * F g k * u g) (μ.prod ν) :=
      (hu.comp_fst ν).bdd_mul ((a.continuous.comp continuous_snd).mul hF).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => by
          rw [norm_mul]
          exact mul_le_mul (a.norm_coe_le_norm _) (hB _) (norm_nonneg _) (norm_nonneg _))
    calc
      ∫ g, weightedAverage ν a ψ g * Φ g ∂μ =
          ∫ g, ∫ k, a k * F g k * u g ∂ν ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
        change (∫ k, a k * F g k ∂ν) * Φ g = ∫ k, a k * F g k * u g ∂ν
        rw [← integral_mul_const]
        refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
        change a k * F g k * Φ g = a k * F g k * u g
        simp only [mul_assoc, hcut g k]
      _ = ∫ k, ∫ g, a k * F g k * u g ∂μ ∂ν := integral_integral_swap hint
      _ = ∫ k, a k * d k ∂ν := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
        change (∫ g, a k * F g k * u g ∂μ) = a k * leftTranslatePairing μ ψ Φ k
        rw [hpair]
        simp only [mul_assoc, integral_const_mul]

/-- If pairings of two compactly supported tests against locally integrable
functions agree after all finite left-type averages, their unaveraged
pairings agree. -/
theorem integral_eq_of_integral_weightedAverage_eq_of_isLeftFinite [ν.IsOpenPosMeasure]
    (hsep : ∀ x y : K, x ≠ y → ∃ a : C(K, ℂ), IsLeftFinite a ∧ a x ≠ a y)
    {ψ φ Φ Ψ : G → ℂ}
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) (hΦ : LocallyIntegrable Φ μ)
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hΨ : LocallyIntegrable Ψ μ)
    (h : ∀ a : C(K, ℂ), IsLeftFinite a →
      (∫ g, weightedAverage ν a ψ g * Φ g ∂μ) = ∫ g, weightedAverage ν a φ g * Ψ g ∂μ) :
    (∫ g, ψ g * Φ g ∂μ) = ∫ g, φ g * Ψ g ∂μ := by
  obtain ⟨d, hd, hda⟩ := exists_leftTranslatePairing μ ν hψ hψc hΦ
  obtain ⟨e, he, hea⟩ := exists_leftTranslatePairing μ ν hφ hφc hΨ
  let c := d - e
  let L (a : C(K, ℂ)) := ∫ k, (starRingEnd ℂ) (a k) * c k ∂ν
  have hf (a : C(K, ℂ)) (ha : IsLeftFinite a) : L a = 0 := by
    have H := h (star a) ha.star
    rw [hda, hea] at H
    change (∫ k, (starRingEnd ℂ) (a k) * (d k - e k) ∂ν) = 0
    simp only [mul_sub]
    have hd' : Integrable (fun k => (starRingEnd ℂ) (a k) * d k) ν :=
      integrable_of_continuous ν ((Complex.continuous_conj.comp a.continuous).mul d.continuous)
    have he' : Integrable (fun k => (starRingEnd ℂ) (a k) * e k) ν :=
      integrable_of_continuous ν ((Complex.continuous_conj.comp a.continuous).mul e.continuous)
    rw [integral_sub hd' he']
    exact sub_eq_zero.mpr H
  have hclosed : IsClosed {a | L a = 0} :=
    isClosed_eq (continuous_integral_conj_mul ν c) continuous_const
  have hc : c ∈ closure {a : C(K, ℂ) | IsLeftFinite a} := by
    apply Metric.mem_closure_iff.mpr
    intro r hr
    obtain ⟨a, ha, hca⟩ := exists_isLeftFinite_dist_lt hsep c hr
    exact ⟨a, ha, by rwa [dist_comm]⟩
  have hl : L c = 0 := closure_minimal (fun a ha => hf a ha) hclosed hc
  rw [← hd, ← he]
  exact sub_eq_zero.mp (eq_zero_of_integral_conj_mul_self ν c hl 1)

end Langlands.Analysis.CompactAverage
