import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Metrizable.Urysohn

/-! # Measures glued along a countable partition into open pieces -/

namespace Langlands.Analysis

open Set MeasureTheory Topology Filter

variable {ι X : Type*} {Q : ι → Type*} [TopologicalSpace X] [∀ i, TopologicalSpace (Q i)]

/-- A family of open embeddings whose images partition `X`. -/
structure IsOpenPartition (e : ∀ i, Q i → X) : Prop where
  isOpenEmbedding : ∀ i, IsOpenEmbedding (e i)
  disjoint : Pairwise fun i j => Disjoint (range (e i)) (range (e j))
  cover : ∀ a, ∃ i, a ∈ range (e i)

/-- The sum of the pushforwards of measures on the pieces. -/
noncomputable def glueMeasure [MeasurableSpace X] [∀ i, MeasurableSpace (Q i)]
    (e : ∀ i, Q i → X) (ν : ∀ i, Measure (Q i)) : Measure X :=
  Measure.sum fun i => (ν i).map (e i)

namespace IsOpenPartition

variable {e : ∀ i, Q i → X} (h : IsOpenPartition e)
include h

theorem preimage_image_of_ne {i j : ι} (hij : i ≠ j) (s : Set (Q i)) :
    e j ⁻¹' (e i '' s) = ∅ := by
  ext q
  simp only [mem_preimage, mem_image, mem_empty_iff_false, iff_false, not_exists, not_and]
  intro p _ hp
  exact disjoint_left.mp (h.disjoint hij) ⟨p, rfl⟩ ⟨q, hp.symm⟩

theorem iUnion_image_preimage (A : Set X) : ⋃ i, e i '' (e i ⁻¹' A) = A := by
  ext a
  simp only [mem_iUnion, image_preimage_eq_inter_range, mem_inter_iff]
  refine ⟨fun ⟨_, ha, _⟩ => ha, fun ha => ?_⟩
  obtain ⟨i, hi⟩ := h.cover a
  exact ⟨i, ha, hi⟩

theorem isClopen_range (i : ι) : IsClopen (range (e i)) := by
  refine ⟨?_, (h.isOpenEmbedding i).isOpen_range⟩
  have hc : (range (e i))ᶜ = ⋃ (j : ι) (_ : j ≠ i), range (e j) := by
    ext a
    simp only [mem_compl_iff, mem_iUnion, exists_prop]
    refine ⟨fun ha => ?_, fun ⟨j, hj, hja⟩ ha => disjoint_left.mp (h.disjoint hj) hja ha⟩
    obtain ⟨j, hj⟩ := h.cover a
    exact ⟨j, fun hji => ha (hji ▸ hj), hj⟩
  rw [← isOpen_compl_iff, hc]
  exact isOpen_biUnion fun j _ => (h.isOpenEmbedding j).isOpen_range

theorem isClosedEmbedding (i : ι) : IsClosedEmbedding (e i) :=
  ⟨(h.isOpenEmbedding i).isEmbedding, (h.isClopen_range i).isClosed⟩

theorem t2Space [∀ i, T2Space (Q i)] : T2Space X := by
  refine ⟨fun a b hab => ?_⟩
  obtain ⟨i, p, rfl⟩ := h.cover a
  obtain ⟨j, q, rfl⟩ := h.cover b
  by_cases hij : i = j
  · subst hij
    have hpq : p ≠ q := fun hpq => hab (hpq ▸ rfl)
    obtain ⟨u, v, hu, hv, hpu, hqv, huv⟩ := t2_separation hpq
    exact ⟨e i '' u, e i '' v, (h.isOpenEmbedding i).isOpenMap u hu,
      (h.isOpenEmbedding i).isOpenMap v hv, mem_image_of_mem _ hpu, mem_image_of_mem _ hqv,
      (disjoint_image_iff (h.isOpenEmbedding i).injective).mpr huv⟩
  · exact ⟨range (e i), range (e j), (h.isOpenEmbedding i).isOpen_range,
      (h.isOpenEmbedding j).isOpen_range, mem_range_self p, mem_range_self q, h.disjoint hij⟩

theorem locallyCompactSpace [∀ i, LocallyCompactSpace (Q i)] : LocallyCompactSpace X := by
  refine ⟨fun a n hn => ?_⟩
  obtain ⟨i, p, rfl⟩ := h.cover a
  have hpre : e i ⁻¹' n ∈ 𝓝 p := (h.isOpenEmbedding i).continuous.continuousAt.preimage_mem_nhds hn
  obtain ⟨s, hs, hsn, hsc⟩ := local_compact_nhds hpre
  exact ⟨e i '' s, (h.isOpenEmbedding i).isOpenMap.image_mem_nhds hs,
    (image_subset_iff.mpr hsn), hsc.image (h.isOpenEmbedding i).continuous⟩

theorem secondCountableTopology [Countable ι] [∀ i, SecondCountableTopology (Q i)] :
    SecondCountableTopology X := by
  have : ∀ i, SecondCountableTopology (range (e i)) := fun i =>
    (h.isOpenEmbedding i).isEmbedding.toHomeomorph.symm.secondCountableTopology
  refine TopologicalSpace.secondCountableTopology_of_countable_cover
    (fun i => (h.isOpenEmbedding i).isOpen_range) ?_
  simpa using h.iUnion_image_preimage univ

variable [MeasurableSpace X] [BorelSpace X] [∀ i, MeasurableSpace (Q i)] [∀ i, BorelSpace (Q i)]

theorem measurableEmbedding (i : ι) : MeasurableEmbedding (e i) :=
  (h.isOpenEmbedding i).measurableEmbedding

theorem glueMeasure_image (ν : ∀ i, Measure (Q i)) (i : ι) {s : Set (Q i)}
    (hs : MeasurableSet s) : glueMeasure e ν (e i '' s) = ν i s := by
  rw [glueMeasure, Measure.sum_apply _ ((h.measurableEmbedding i).measurableSet_image' hs),
    tsum_eq_single i]
  · rw [(h.measurableEmbedding i).map_apply, (h.isOpenEmbedding i).injective.preimage_image]
  · intro j hj
    rw [(h.measurableEmbedding j).map_apply, h.preimage_image_of_ne (Ne.symm hj), measure_empty]

theorem measure_eq_tsum [Countable ι] (μ : Measure X) {A : Set X} (hA : MeasurableSet A) :
    μ A = ∑' i, μ (e i '' (e i ⁻¹' A)) := by
  conv_lhs => rw [← h.iUnion_image_preimage A]
  refine measure_iUnion ?_ fun i =>
    (h.measurableEmbedding i).measurableSet_image' ((h.measurableEmbedding i).measurable hA)
  intro i j hij
  exact (h.disjoint hij).mono (image_subset_range _ _) (image_subset_range _ _)

/-- A measure is determined by its values on the measurable subsets of the pieces. -/
theorem eq_glueMeasure [Countable ι] {μ : Measure X} {ν : ∀ i, Measure (Q i)}
    (hμ : ∀ i s, MeasurableSet s → μ (e i '' s) = ν i s) : μ = glueMeasure e ν := by
  ext A hA
  rw [h.measure_eq_tsum μ hA, h.measure_eq_tsum (glueMeasure e ν) hA]
  congr 1
  funext i
  have hs := (h.measurableEmbedding i).measurable hA
  rw [hμ i _ hs, h.glueMeasure_image ν i hs]

theorem isOpenPosMeasure_glueMeasure {ν : ∀ i, Measure (Q i)} [∀ i, (ν i).IsOpenPosMeasure] :
    (glueMeasure e ν).IsOpenPosMeasure := by
  refine ⟨fun U hU hne => ?_⟩
  obtain ⟨a, ha⟩ := hne
  obtain ⟨i, p, rfl⟩ := h.cover a
  have hpre : IsOpen (e i ⁻¹' U) := hU.preimage (h.isOpenEmbedding i).continuous
  have hpos : ν i (e i ⁻¹' U) ≠ 0 := hpre.measure_ne_zero (ν i) ⟨p, ha⟩
  intro h0
  apply hpos
  rw [← h.glueMeasure_image ν i hpre.measurableSet]
  exact measure_mono_null (image_preimage_subset _ _) h0

theorem isFiniteMeasureOnCompacts_glueMeasure [∀ i, T2Space (Q i)] {ν : ∀ i, Measure (Q i)}
    [∀ i, IsFiniteMeasureOnCompacts (ν i)] : IsFiniteMeasureOnCompacts (glueMeasure e ν) := by
  refine ⟨fun K hK => ?_⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun i => range (e i))
    (fun i => (h.isOpenEmbedding i).isOpen_range) (fun a _ => mem_iUnion.mpr (h.cover a))
  have hsub : K ⊆ ⋃ i ∈ t, e i '' (e i ⁻¹' K) := by
    intro a ha
    obtain ⟨i, hi, hai⟩ := mem_iUnion₂.mp (ht ha)
    exact mem_iUnion₂.mpr ⟨i, hi, by rw [image_preimage_eq_inter_range]; exact ⟨ha, hai⟩⟩
  refine lt_of_le_of_lt (measure_mono hsub) (lt_of_le_of_lt (measure_biUnion_finset_le _ _) ?_)
  refine ENNReal.sum_lt_top.mpr fun i _ => ?_
  have hc : IsCompact (e i ⁻¹' K) := (h.isClosedEmbedding i).isCompact_preimage hK
  rw [h.glueMeasure_image ν i hc.measurableSet]
  exact hc.measure_lt_top

/-- Pieces that are locally compact, Hausdorff and second countable, with measures finite on
compacts, give a regular glued measure. -/
theorem regular_glueMeasure [Countable ι] [∀ i, T2Space (Q i)] [∀ i, LocallyCompactSpace (Q i)]
    [∀ i, SecondCountableTopology (Q i)] {ν : ∀ i, Measure (Q i)}
    [∀ i, IsFiniteMeasureOnCompacts (ν i)] : (glueMeasure e ν).Regular := by
  have := h.t2Space
  have := h.locallyCompactSpace
  have := h.secondCountableTopology
  have := h.isFiniteMeasureOnCompacts_glueMeasure (ν := ν)
  infer_instance

end IsOpenPartition

end Langlands.Analysis
