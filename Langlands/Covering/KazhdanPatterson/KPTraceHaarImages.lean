import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Maps.Proper.Basic

/-! # Haar images of proper homomorphisms -/
noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory _root_.MeasureTheory.Measure Filter _root_.Topology Set
open scoped NNReal

section
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  [BorelSpace X] [BorelSpace Y] [BorelSpace Z]
  {f : X → Z} {g : Y → Z} {μ : Measure X} {ν : Measure Y}

private theorem range_subset_of_map [Measure.IsOpenPosMeasure μ]
    (hf : IsProperMap f) (hg : IsProperMap g) (h : μ.map f = ν.map g) : range f ⊆ range g := by
  rintro _ ⟨x,rfl⟩
  by_contra hx
  have hu := hg.isClosed_range.isOpen_compl
  have hp := (hu.preimage hf.continuous).measure_pos μ ⟨x,hx⟩
  rw [← Measure.map_apply hf.continuous.measurable hu.measurableSet,h,
    Measure.map_apply hg.continuous.measurable hu.measurableSet] at hp
  have he : g ⁻¹' (range g)ᶜ = ∅ := Set.eq_empty_of_forall_notMem fun y hy => hy ⟨y,rfl⟩
  rw [he,measure_empty] at hp
  exact lt_irrefl _ hp

theorem kpTrace_range_of_map [Measure.IsOpenPosMeasure μ] [Measure.IsOpenPosMeasure ν]
    (hf : IsProperMap f) (hg : IsProperMap g) (h : μ.map f = ν.map g) : range f = range g :=
  Set.Subset.antisymm (range_subset_of_map hf hg h) (range_subset_of_map hg hf h.symm)
end

private theorem range_measure {X Z : Type} [Group X] [Group Z]
    [TopologicalSpace X] [IsTopologicalGroup X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Z] [IsTopologicalGroup Z] [MeasurableSpace Z] [BorelSpace Z]
    (f : X →* Z) (hf : IsProperMap f) (μ : Measure X) [μ.IsHaarMeasure]
    (S : Subgroup Z) [MeasurableSpace S] [BorelSpace S] (hS : range f = S) :
    ∃ m : Measure S, m.IsHaarMeasure ∧ m.map Subtype.val = μ.map f := by
  let p := f.codRestrict S fun x => by
    change f x ∈ (S : Set Z)
    rw [← hS]
    exact ⟨x,rfl⟩
  have hp : IsProperMap p := isProperMap_of_comp_of_inj (hf.continuous.subtype_mk _)
    continuous_subtype_val hf Subtype.val_injective
  have hs : Function.Surjective p := by
    intro y
    obtain ⟨x,hx⟩ := show y.val ∈ range f by rw [hS]; exact y.property
    exact ⟨x,Subtype.ext hx⟩
  refine ⟨μ.map p,isHaarMeasure_map μ p hp.continuous hs
    (hasBasis_cocompact.tendsto_right_iff.mpr fun _ hk =>
      (hp.isCompact_preimage hk).compl_mem_cocompact),?_⟩
  rw [Measure.map_map continuous_subtype_val.measurable hp.continuous.measurable]
  rfl

/-- For proper homomorphisms, equality of ranges is equivalent to the
existence of a Haar measure giving the same pushforward. -/
def KPTraceHaarImagesStatement : Prop :=
  ∀ {X Y Z : Type} [Group X] [Group Y] [Group Z]
    [TopologicalSpace X] [IsTopologicalGroup X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [IsTopologicalGroup Y] [MeasurableSpace Y] [BorelSpace Y]
    [LocallyCompactSpace Y]
    [TopologicalSpace Z] [IsTopologicalGroup Z] [MeasurableSpace Z] [BorelSpace Z]
    [LocallyCompactSpace Z] [SecondCountableTopology Z]
    (f : X →* Z) (g : Y →* Z), IsProperMap f → IsProperMap g →
    ∀ (μ : Measure X) [μ.IsHaarMeasure],
      range f = range g ↔ ∃ ν : Measure Y, ν.IsHaarMeasure ∧ ν.map g = μ.map f

theorem kpTraceHaarImages : KPTraceHaarImagesStatement := by
  intro X Y Z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f g hf hg μ _
  constructor
  · intro h
    let S := f.range
    let : MeasurableSpace S := borel _
    have : BorelSpace S := ⟨rfl⟩
    have : LocallyCompactSpace S := (show IsClosed (S : Set Z) from hf.isClosed_range).locallyCompactSpace
    have : SecondCountableTopology S := Topology.IsEmbedding.subtypeVal.secondCountableTopology
    let ν : Measure Y := Measure.haar
    obtain ⟨m,hm,em⟩ := range_measure f hf μ S rfl
    obtain ⟨n,hn,en⟩ := range_measure g hg ν S h.symm
    let b := haarScalarFactor m n
    have hb : 0 < b := haarScalarFactor_pos_of_isHaarMeasure m n
    have he : m = b • n := isMulLeftInvariant_eq_smul _ _
    refine ⟨b • ν,IsHaarMeasure.nnreal_smul _ hb.ne',?_⟩
    rw [Measure.map_smul _ hg.continuous.measurable.aemeasurable,← em,← en,he,
      Measure.map_smul _ continuous_subtype_val.measurable.aemeasurable]
  · rintro ⟨ν,hν,h⟩
    exact kpTrace_range_of_map hf hg h.symm

end Langlands.KazhdanPatterson
