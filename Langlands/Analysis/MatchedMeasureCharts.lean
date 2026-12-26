import Langlands.Analysis.Local.QuotientKernelCancellation

/-! # Comparing two Borel measures in overlapping open charts -/

noncomputable section

namespace Langlands.Analysis

open MeasureTheory MeasureTheory.Measure Set Topology QuotientIntegration

universe u v w

variable {X : Type v} {Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
  {e : X ≃ Y} {μ : Measure X} {ν : Measure Y}

/-- Local comparison at a point. The common parameter space needs no measure. -/
def MatchedMeasureCharts (e : X ≃ Y) (μ : Measure X) (ν : Measure Y) (x : X) : Prop :=
  ∃ (U : Type u) (_ : TopologicalSpace U) (a : U → X),
    letI := borel U
    x ∈ range a ∧ IsOpenEmbedding a ∧ IsOpenEmbedding (e ∘ a) ∧
    ∀ s, MeasurableSet s → μ (a '' s) = ν ((e ∘ a) '' s)

namespace MatchedMeasureCharts

/-- Agreement in charts makes the set equivalence a homeomorphism. -/
def homeomorph (h : ∀ x, MatchedMeasureCharts.{u} e μ ν x) : X ≃ₜ Y := by
  refine e.toHomeomorphOfContinuousOpen (continuous_def.mpr ?_) ?_
  · intro s hs
    refine isOpen_iff_forall_mem_open.mpr fun x hx => ?_
    obtain ⟨U, t, a, ⟨z, rfl⟩, ha, hb, -⟩ := h x
    exact ⟨a '' ((e ∘ a) ⁻¹' s), by rintro _ ⟨b, hb, rfl⟩; exact hb,
      ha.isOpenMap _ (hs.preimage hb.continuous), z, hx, rfl⟩
  · intro s hs
    refine isOpen_iff_forall_mem_open.mpr ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨U, t, a, ⟨z, rfl⟩, ha, hb, -⟩ := h x
    refine ⟨(e ∘ a) '' (a ⁻¹' s), ?_, hb.isOpenMap _ (hs.preimage ha.continuous), z, hx, rfl⟩
    rw [Set.image_comp]
    exact image_mono (image_preimage_subset _ _)

/-- A countable subcover suffices even when the charts overlap. -/
theorem measurePreserving [SecondCountableTopology Y]
    (h : ∀ x, MatchedMeasureCharts.{u} e μ ν x) : MeasurePreserving e μ ν := by
  have he : Measurable e := (homeomorph h).continuous.measurable
  refine ⟨he, ?_⟩
  have hlocal (x : X) : ∃ V : Set Y, e x ∈ V ∧ IsOpen V ∧
      (μ.map e).restrict V = ν.restrict V := by
    obtain ⟨U, t, a, ⟨z, rfl⟩, ha, hb, hm⟩ := h x
    let := borel U
    let : BorelSpace U := ⟨rfl⟩
    refine ⟨range (e ∘ a), ⟨z, rfl⟩, hb.isOpen_range, ?_⟩
    ext s hs
    rw [restrict_apply hs, restrict_apply hs, Measure.map_apply he (hs.inter hb.isOpen_range.measurableSet)]
    have hset : (e ∘ a) '' ((e ∘ a) ⁻¹' s) = s ∩ range (e ∘ a) := image_preimage_eq_inter_range
    rw [← hset, image_comp, Set.preimage_image_eq _ e.injective]
    simpa only [Set.image_comp] using hm _ (hs.preimage hb.continuous.measurable)
  choose V hv ho hm using hlocal
  obtain ⟨T, hT, ht⟩ := TopologicalSpace.isOpen_iUnion_countable V ho
  have hcov : ⋃ i ∈ T, V i = univ := by
    rw [ht, eq_univ_iff_forall]
    intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    exact mem_iUnion.mpr ⟨x, hv x⟩
  exact Measure.ext_of_biUnion_eq_univ hT hcov fun i _ => hm i

section Projections

variable {C : Type u} [Group C] [TopologicalSpace C] [IsTopologicalGroup C]
  [T2Space C] [LocallyCompactSpace C] [SecondCountableTopology C]
  [MeasurableSpace C] [BorelSpace C] {L : Subgroup C} [MeasurableSpace L] [BorelSpace L]
  {G J : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {H : Subgroup G} [MeasurableSpace H] [BorelSpace H]
  [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
  [Group J] [TopologicalSpace J] [IsTopologicalGroup J]
  [T2Space J] [LocallyCompactSpace J] [SecondCountableTopology J]
  [MeasurableSpace J] [BorelSpace J] {K : Subgroup J} [MeasurableSpace K] [BorelSpace K]
  [MeasurableSpace (LeftQuotient K)] [BorelSpace (LeftQuotient K)]
  {dc : Measure C} {dl : Measure L} {dg : Measure G} {dh : Measure H}
  {dj : Measure J} {dk : Measure K} {da : Measure (LeftQuotient H)} {db : Measure (LeftQuotient K)}
  [IsFiniteMeasureOnCompacts dg] [dh.IsMulRightInvariant] [IsFiniteMeasureOnCompacts dh]
  [IsFiniteMeasureOnCompacts dj] [dk.IsMulRightInvariant] [IsFiniteMeasureOnCompacts dk]
  [dl.IsMulRightInvariant] [IsFiniteMeasureOnCompacts dl] [dl.IsOpenPosMeasure]

omit [BorelSpace X] [BorelSpace Y] in
/-- Charts from two group projections with compatible kernel normalizations. -/
theorem of_projections {p : OpenProjection L H} {r : OpenProjection L K}
    (hp : p.SameKernel dc dl dg dh) (hr : r.SameKernel dc dl dj dk)
    (hh : IsClosed (H : Set G)) (hk : IsClosed (K : Set J))
    (ha : IsCompatible H dg dh da) (hb : IsCompatible K dj dk db)
    {a : LeftQuotient H → X} {b : LeftQuotient K → Y}
    (hoa : IsOpenEmbedding a) (hob : IsOpenEmbedding b)
    (hma : ∀ s, MeasurableSet s → da s = μ (a '' s))
    (hmb : ∀ s, MeasurableSet s → db s = ν (b '' s))
    (he : ∀ c, e (a (leftQuotientMap H (p.hom c))) = b (leftQuotientMap K (r.hom c)))
    {x : X} (hx : x = a (leftQuotientMap H 1)) : MatchedMeasureCharts.{u} e μ ν x := by
  have heq : e ∘ (a ∘ p.chart) = b ∘ r.chart := by
    funext q
    obtain ⟨c, rfl⟩ := (leftQuotient_isOpenQuotientMap L).surjective q
    exact he c
  refine ⟨LeftQuotient L, inferInstance, a ∘ p.chart, ?_, hoa.comp p.isOpenEmbedding_chart,
    heq.symm ▸ hob.comp r.isOpenEmbedding_chart, ?_⟩
  · exact ⟨leftQuotientMap L 1, by simp only [Function.comp_apply, p.chart_mk, map_one, hx]⟩
  · let := borel (LeftQuotient L)
    let : BorelSpace (LeftQuotient L) := ⟨rfl⟩
    intro s hs
    have hl : IsClosed (L : Set C) := by
      have h : (L : Set C) = p.hom ⁻¹' (H : Set G) := congrArg SetLike.coe p.comap
      exact h.symm ▸ hh.preimage p.continuous
    obtain ⟨ρ, -, hρ, -⟩ := exists_continuous_isNormalizingFunction L hl dl
    rw [heq, Set.image_comp, Set.image_comp,
      ← hma _ (p.isOpenEmbedding_chart.measurableEmbedding.measurableSet_image' hs),
      ← hmb _ (r.isOpenEmbedding_chart.measurableEmbedding.measurableSet_image' hs),
      hp.measure_chart hh ha hρ hs, hr.measure_chart hk hb hρ hs]

end Projections
end MatchedMeasureCharts
end Langlands.Analysis
