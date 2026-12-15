import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.OpenSubgroup

/-! # Extending a test through a split projection at a compact level -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory Set Filter _root_.Topology
open scoped NNReal Pointwise
variable {E A : Type*} [Group E] [Group A]
  (p : E →* A) (s : A →* E) (L : Subgroup E)

/-- The subgroup where the component complementary to the section lies in `L`. -/
def kpSplitLevel (hs : ∀ a, p (s a) = a) (hc : ∀ a x, p x = 1 → Commute (s a) x) : Subgroup E where
  carrier := {x | (s (p x))⁻¹ * x ∈ L}
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy
    have h := hc (p y) ((s (p x))⁻¹ * x) (by rw [map_mul, map_inv, hs, inv_mul_cancel])
    change (s (p (x * y)))⁻¹ * (x * y) ∈ L
    rw [map_mul, map_mul, mul_inv_rev, mul_assoc, ← mul_assoc (s (p x))⁻¹,
      ← mul_assoc, h.inv_left.eq, mul_assoc]
    exact L.mul_mem hx hy
  inv_mem' := by
    intro x hx
    have h := hc (p x) ((s (p x))⁻¹ * x) (by rw [map_mul, map_inv, hs, inv_mul_cancel])
    change (s (p x⁻¹))⁻¹ * x⁻¹ ∈ L
    have he := h.inv_right.eq
    rw [mul_inv_rev, inv_inv, ← mul_assoc] at he
    have he' : s (p x) * x⁻¹ = x⁻¹ * s (p x) := mul_right_cancel he
    rw [map_inv, map_inv, inv_inv, he']
    simpa only [mul_inv_rev, inv_inv] using L.inv_mem (show (s (p x))⁻¹ * x ∈ L from hx)

variable {p s L} (hs : ∀ a, p (s a) = a) (hc : ∀ a x, p x = 1 → Commute (s a) x)
  (hL : L ≤ p.ker)
local notation "W" => kpSplitLevel p s L hs hc

include hL in
theorem le_kpSplitLevel : L ≤ W := by
  intro x hx
  change (s (p x))⁻¹ * x ∈ L
  rwa [show p x = 1 from hL hx, map_one, inv_one, one_mul]

theorem mem_kpSplitLevel (a : A) : s a ∈ W := by
  change (s (p (s a)))⁻¹ * s a ∈ L
  rw [hs, inv_mul_cancel]
  exact L.one_mem

variable [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
  [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A]
  (hp : Continuous p) (ht : Continuous s) (hK : IsCompact (L : Set E))
  (ho : ∀ᶠ x in 𝓝 (1 : E), p x = 1 → x ∈ L)

omit [IsTopologicalGroup A] [T2Space A] in
include hp ht hK ho in
theorem isClopen_kpSplitLevel : IsClopen (W : Set E) := by
  have h : Continuous (fun x => (s (p x))⁻¹ * x) := (ht.comp hp).inv.mul continuous_id
  refine ⟨hK.isClosed.preimage h, (W).isOpen_of_mem_nhds (g := 1) ?_⟩
  have h' := (h.tendsto' 1 1 (by simp)).eventually ho
  exact h'.mono fun x hx => hx (by rw [map_mul, map_inv, hs, inv_mul_cancel])

omit [T2Space E] [IsTopologicalGroup A] [T2Space A] in
include ht hK hL in
theorem isCompact_preimage_kpSplitLevel {S : Set A} (hS : IsCompact S) :
    IsCompact (p ⁻¹' S ∩ (W : Set E)) := by
  have he : p ⁻¹' S ∩ (W : Set E) = (s '' S) * (L : Set E) := by
    ext x
    constructor
    · intro hx
      exact ⟨s (p x), ⟨p x,hx.1,rfl⟩, (s (p x))⁻¹ * x, hx.2, mul_inv_cancel_left _ _⟩
    · rintro ⟨_, ⟨a,ha,rfl⟩, b,hb,rfl⟩
      refine ⟨?_, (W).mul_mem (mem_kpSplitLevel hs hc a) (le_kpSplitLevel hs hc hL hb)⟩
      rw [mem_preimage, map_mul, hs, show p b = 1 from hL hb, mul_one]
      exact ha
  rw [he]
  exact (hS.image ht).mul hK

omit [IsTopologicalGroup A] [T2Space A] in
include hp ht hK hL ho in
theorem kpSplitLevel_test {f : A → ℂ} (hf : Continuous f) (hf' : HasCompactSupport f) :
    Continuous ((W : Set E).indicator (f ∘ p)) ∧ HasCompactSupport ((W : Set E).indicator (f ∘ p)) := by
  refine ⟨(isClopen_kpSplitLevel hs hc hp ht hK ho).continuous_indicator (hf.comp hp), ?_⟩
  have h := isCompact_preimage_kpSplitLevel hs hc hL ht hK hf'.isCompact
  apply h.of_isClosed_subset isClosed_closure
  apply closure_minimal _ h.isClosed
  intro x hx
  have hw : x ∈ W := by
    by_contra hn
    exact hx (indicator_of_notMem hn _)
  have hh : f (p x) ≠ 0 := by
    simpa only [Function.mem_support, indicator_of_mem hw, Function.comp_apply] using hx
  exact ⟨subset_tsupport f hh, hw⟩

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace A] [BorelSpace A]
  (μ : Measure E) [μ.IsHaarMeasure]

include hp ht hK hL ho in
theorem isHaarMeasure_kpSplitLevel : ((μ.restrict (W : Set E)).map p).IsHaarMeasure := by
  have hw := (isClopen_kpSplitLevel hs hc hp ht hK ho).isOpen
  have h (S : Set A) (hS : MeasurableSet S) :
      (μ.restrict (W : Set E)).map p S = μ (p ⁻¹' S ∩ (W : Set E)) := by
    rw [Measure.map_apply hp.measurable hS, Measure.restrict_apply (hp.measurable hS)]
  refine { lt_top_of_isCompact := ?_, map_mul_left_eq_self := ?_, open_pos := ?_ }
  · intro S hS
    rw [h S hS.isClosed.measurableSet]
    exact (isCompact_preimage_kpSplitLevel hs hc hL ht hK hS).measure_lt_top
  · intro a
    ext S hS
    have hm : Continuous (fun x : A => a * x) := continuous_const.mul continuous_id
    rw [Measure.map_apply hm.measurable hS, h _ (hm.measurable hS), h S hS,
      ← measure_preimage_mul μ (s a) (p ⁻¹' S ∩ (W : Set E))]
    congr 1
    ext x
    simp only [mem_inter_iff, mem_preimage, map_mul, hs, SetLike.mem_coe,
      (W).mul_mem_cancel_left (mem_kpSplitLevel hs hc a)]
  · rintro S hS ⟨a, ha⟩
    rw [h S hS.measurableSet]
    exact ((hS.preimage hp).inter hw).measure_ne_zero μ ⟨s a, by rwa [mem_preimage, hs],
      mem_kpSplitLevel hs hc a⟩

variable [LocallyCompactSpace A] [SecondCountableTopology A] (m : Measure A) [m.IsHaarMeasure]

include hp ht hK hL ho in
theorem exists_kpSplitLevel_integral {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ (f : A → ℂ), Continuous f → ∀ (u : E → H),
      Continuous (u ∘ s) → (∀ x b, b ∈ L → u (x * b) = u x) →
      (∫ a, f a • u (s a) ∂m) = c • ∫ x, (W : Set E).indicator (f ∘ p) x • u x ∂μ := by
  let ν := (μ.restrict (W : Set E)).map p
  have : ν.IsHaarMeasure := isHaarMeasure_kpSplitLevel hs hc hL hp ht hK ho μ
  refine ⟨Measure.haarScalarFactor m ν, Measure.haarScalarFactor_pos_of_isHaarMeasure m ν,
    fun f hf u hu hinv => ?_⟩
  have hfm : StronglyMeasurable (fun a => f a • u (s a)) := (hf.smul hu).stronglyMeasurable
  have he : (∫ a, f a • u (s a) ∂ν) = ∫ x, (W : Set E).indicator (f ∘ p) x • u x ∂μ := by
    unfold ν
    rw [integral_map_of_stronglyMeasurable hp.measurable hfm,
      ← integral_indicator (isClopen_kpSplitLevel hs hc hp ht hK ho).isOpen.measurableSet]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ W
    · simp only [indicator_of_mem hx, Function.comp_apply]
      have h := hinv (s (p x)) ((s (p x))⁻¹ * x) hx
      rw [mul_inv_cancel_left] at h
      rw [h]
    · simp only [indicator_of_notMem hx, zero_smul]
  rw [← he, ← integral_smul_nnreal_measure, ← Measure.isMulLeftInvariant_eq_smul m ν]

end Langlands.KazhdanPatterson
