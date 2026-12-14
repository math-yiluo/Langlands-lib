import Langlands.Covering.KazhdanPatterson.KPTraceRestrictedTest
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.UrysohnsLemma

/-! # Simultaneous local and global normalization of reference functions -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open Filter Function _root_.MeasureTheory
open scoped RestrictedProduct Classical

section Local

variable {A : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  [LocallyCompactSpace A] [MeasurableSpace A] [BorelSpace A]

/-- Scale Haar by the reciprocal integral of a real reference function. -/
def kpTraceNormalizedHaar (b : A → ℝ) : Measure A :=
  ENNReal.ofReal (∫ x, b x ∂Measure.haar)⁻¹ • Measure.haar

theorem kpTraceNormalizedHaar_spec {b : A → ℝ} (hb : Continuous b) (hK : HasCompactSupport b)
    (hn : ∀ x, 0 ≤ b x) (h1 : b 1 ≠ 0) :
    (kpTraceNormalizedHaar b).IsHaarMeasure ∧ (∫ x, (b x : ℂ) ∂kpTraceNormalizedHaar b) = 1 := by
  have hp := hb.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := Measure.haar) hK hn h1
  unfold kpTraceNormalizedHaar
  refine ⟨Measure.IsHaarMeasure.smul _ (ENNReal.ofReal_pos.mpr (inv_pos.mpr hp)).ne'
    ENNReal.ofReal_ne_top, ?_⟩
  rw [integral_complex_ofReal, integral_smul_measure, ENNReal.toReal_ofReal (inv_pos.mpr hp).le,
    smul_eq_mul, inv_mul_cancel₀ hp.ne', Complex.ofReal_one]

end Local

private theorem exists_reference_at {R : Type*} [TopologicalSpace R] [T2Space R]
    [LocallyCompactSpace R] (U : Set R) (x : R) :
    ∃ b : R → ℝ, Continuous b ∧ HasCompactSupport b ∧ (∀ y, 0 ≤ b y) ∧ b x ≠ 0 ∧
      (IsCompact U → IsOpen U → x ∈ U → (∀ y, b y = if y ∈ U then 1 else 0) ∧ tsupport b ⊆ U) := by
  by_cases h : IsCompact U ∧ IsOpen U ∧ x ∈ U
  · obtain ⟨hK,hU,hx⟩ := h
    let b := U.indicator (fun _ => (1 : ℝ))
    have he (y : R) : b y = if y ∈ U then 1 else 0 := by
      by_cases hy : y ∈ U <;> simp [b,hy]
    have hs : support b ⊆ U := fun y hy => by
      by_contra hn
      exact hy (by rw [he, ite_eq_right hn])
    exact ⟨b, (show IsClopen U from ⟨hK.isClosed,hU⟩).continuous_indicator continuous_const,
      HasCompactSupport.of_support_subset_isCompact hK hs, fun y => by rw [he]; split <;> simp,
      by rw [he, ite_eq_left hx]; exact one_ne_zero,
      fun _ _ _ => ⟨he, closure_minimal hs hK.isClosed⟩⟩
  obtain ⟨f,hf,-,hK,hI⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x := x)) isClosed_empty (Set.disjoint_empty _)
  exact ⟨f, f.continuous, hK, fun y => (hI y).1,
    (show f x = 1 from hf (Set.mem_singleton x)).trans_ne one_ne_zero,
    fun hc ho hx => (h ⟨hc,ho,hx⟩).elim⟩

/-- For compatible proper projections, choose local Haar measures and reference tests
with unit local integrals and a nonzero global integral. -/
theorem kpTraceCentreNormalization {ι : Type*} {R : ι → Type*} {A : ι → Type*} {U : ∀ i, Set (R i)}
    [∀ i, TopologicalSpace (R i)] [∀ i, T2Space (R i)] [∀ i, LocallyCompactSpace (R i)]
    [∀ i, Group (A i)] [∀ i, TopologicalSpace (A i)] [∀ i, IsTopologicalGroup (A i)]
    [∀ i, T2Space (A i)] [∀ i, LocallyCompactSpace (A i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, BorelSpace (A i)]
    {Z : Type*} [One Z] [TopologicalSpace Z] [T2Space Z] [MeasurableSpace Z] [BorelSpace Z]
    (μ : Measure Z) [IsFiniteMeasureOnCompacts μ] [Measure.IsOpenPosMeasure μ]
    {p : Z → Πʳ i, [R i, U i]} (hp : IsProperMap p)
    {a : ∀ i, A i → R i} (ha : ∀ i, IsProperMap (a i)) (he : ∀ i, p 1 i = a i 1)
    (hU : ∀ᶠ i in cofinite, IsCompact (U i) ∧ IsOpen (U i)) :
    ∃ (m : ∀ i, Measure (A i)) (b : ∀ i, A i → ℂ) (B : Z → ℂ),
      (∀ i, (m i).IsHaarMeasure) ∧ (∀ i, Continuous (b i)) ∧ (∀ i, HasCompactSupport (b i)) ∧
      (∀ i, ∫ z, b i z ∂m i = 1) ∧ Continuous B ∧ HasCompactSupport B ∧ (∫ z, B z ∂μ) ≠ 0 ∧
      (∀ z (y : ∀ i, A i), (∀ i, p z i = a i (y i)) → B z = ∏ᶠ i, b i (y i)) ∧
      (∀ᶠ i in cofinite, ∀ z, b i z = if a i z ∈ U i then 1 else 0) := by
  choose f hf hK hn h1 ht using fun i => exists_reference_at (U i) (p 1 i)
  have htail : ∀ᶠ i in cofinite, (∀ y, f i y = if y ∈ U i then 1 else 0) ∧ tsupport (f i) ⊆ U i :=
    (hU.and (p 1).eventually).mono fun i hi => ht i hi.1.1 hi.1.2 hi.2
  obtain ⟨B,hB,hBK,hBn,hBe⟩ := kpTraceRestrictedTest.reference μ hp hf hK
    (htail.mono fun i hi y hy => (hi.1 y).trans (ite_eq_left hy))
    (htail.mono fun _ hi => hi.2) hn 1 h1
  let g := fun i => f i ∘ a i
  have hg (i : ι) : Continuous (g i) := (hf i).comp (ha i).continuous
  have hgK (i : ι) : HasCompactSupport (g i) := by
    apply HasCompactSupport.intro ((ha i).isCompact_preimage (hK i).isCompact)
    exact fun z hz => Classical.byContradiction fun h => hz (subset_tsupport _ h)
  have hm (i : ι) := kpTraceNormalizedHaar_spec (hg i) (hgK i) (fun z => hn i (a i z))
    (show g i 1 ≠ 0 by simpa only [g, comp_apply, ← he i] using h1 i)
  refine ⟨fun i => kpTraceNormalizedHaar (g i), fun i z => (g i z : ℂ), B,
    fun i => (hm i).1, fun i => Complex.continuous_ofReal.comp (hg i), ?_, fun i => (hm i).2,
    hB,hBK,hBn,?_,?_⟩
  · intro i
    exact HasCompactSupport.intro (hgK i).isCompact fun z hz => by
      rw [Complex.ofReal_eq_zero]
      exact Classical.byContradiction fun h => hz (subset_tsupport _ h)
  · intro z y hy
    rw [hBe]
    exact finprod_congr fun i => by rw [hy i]; rfl
  · filter_upwards [htail] with i hi
    intro z
    simp only [g, comp_apply, hi.1, apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero]

end Langlands.KazhdanPatterson
