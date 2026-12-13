import Langlands.Covering.KazhdanPatterson.LocalSplitTopology
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Group.Action

/-! # Compatible Haar measures on local sheets of a split extension -/

namespace Langlands.KazhdanPatterson

open MeasureTheory Set
open scoped Pointwise

/-- A Haar measure upstairs determines a normalization downstairs for which
projection preserves volumes on each translate of the local splitting. -/
def KPLocalSheetMeasureStatement : Prop :=
  ∀ {E G : Type} [Group E] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    {π : E →* G} (D : LocalSplitData π),
    letI := D.topology
    ∀ [MeasurableSpace G] [BorelSpace G] [MeasurableSpace E] [BorelSpace E]
      (ν : Measure E) [ν.IsHaarMeasure], ∃ μ : Measure G, μ.IsHaarMeasure ∧
      ∀ x : E, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ InjOn π U ∧ ∀ J ⊆ U, μ (π '' J) = ν J

theorem kpLocalSheetMeasure : KPLocalSheetMeasureStatement := by
  intro E G _ _ _ _ _ _ _ π D
  let := D.topology
  have := D.isTopologicalGroup
  intro _ _ _ _ ν _
  let i := D.base.toSubgroup.subtype
  let : MeasurableSpace D.base := borel D.base
  have : BorelSpace D.base := ⟨rfl⟩
  have : IsTopologicalGroup D.base := inferInstanceAs (IsTopologicalGroup D.base.toSubgroup)
  have hi : Topology.IsOpenEmbedding i := D.base.isOpen.isOpenEmbedding_subtypeVal
  have hl := D.isOpenEmbedding_lift
  have : LocallyCompactSpace D.base := hi.locallyCompactSpace
  have : SecondCountableTopology D.base := hi.isEmbedding.secondCountableTopology
  let η := (Measure.haar : Measure G)
  have : (η.comap i).IsHaarMeasure := Measure.IsHaarMeasure.comap (mH := inferInstance) η hi
  have : (ν.comap D.lift).IsHaarMeasure := Measure.IsHaarMeasure.comap (mH := inferInstance) ν hl
  let c := Measure.haarScalarFactor (ν.comap D.lift) (η.comap i)
  have hc : 0 < c := Measure.haarScalarFactor_pos_of_isHaarMeasure _ _
  let μ := c • η
  have hm (B : Set D.base) : μ (i '' B) = ν (D.lift '' B) := by
    have he : ν.comap D.lift = c • η.comap i := Measure.isMulLeftInvariant_eq_smul _ _
    rw [← hl.measurableEmbedding.comap_apply ν B, he, Measure.smul_apply, Measure.smul_apply,
      hi.measurableEmbedding.comap_apply]
  refine ⟨μ, Measure.IsHaarMeasure.nnreal_smul η hc.ne', ?_⟩
  have : μ.IsHaarMeasure := Measure.IsHaarMeasure.nnreal_smul η hc.ne'
  intro x
  let f (z : D.base) := x * D.lift z
  have hf : Topology.IsOpenEmbedding f := (Homeomorph.mulLeft x).isOpenEmbedding.comp hl
  refine ⟨range f, hf.isOpen_range, ⟨1, by simp [f]⟩, ?_, ?_⟩
  · rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ huv
    simp only [f, map_mul, D.projects, mul_right_inj] at huv
    exact congrArg f (Subtype.ext huv)
  intro J hJ
  let B := f ⁻¹' J
  have hB : x • (D.lift '' B) = J := by
    change (x * ·) '' (D.lift '' B) = J
    rw [image_image]
    exact image_preimage_eq_of_subset hJ
  have hp : π '' J = (π x) • (i '' B) := by
    change π '' J = (π x * ·) '' (i '' B)
    rw [← hB]
    change π '' ((x * ·) '' (D.lift '' B)) = _
    simp only [image_image, map_mul, D.projects]
    rfl
  rw [hp, measure_smul, hm]
  exact (measure_smul ν x (D.lift '' B)).symm.trans (congrArg ν hB)

end Langlands.KazhdanPatterson
