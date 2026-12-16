import Langlands.Covering.KazhdanPatterson.KPTraceCentralizerMass
import Langlands.HarmonicAnalysis.UnitConjugation.DegreeWindowUnfolding

/-! # Quotient measures of potentially noncompact rational centralizers -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Langlands.KazhdanPatterson
open MeasureTheory QuotientIntegration HarmonicAnalysis.UnitConjugation
open scoped CompactlySupported

private theorem regular_map_proper {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y] [T2Space Y]
    {f : X → Y} (hf : IsProperMap f) (μ : Measure X) [μ.Regular] : (μ.map f).Regular := by
  have hm := hf.continuous.measurable
  have : IsFiniteMeasureOnCompacts (μ.map f) := by
    constructor
    intro K hK
    rw [Measure.map_apply hm hK.measurableSet]
    exact (hf.isCompact_preimage hK).measure_lt_top
  have : (μ.map f).OuterRegular := by
    constructor
    intro A hA r hr
    rw [Measure.map_apply hm hA] at hr
    obtain ⟨U,hU,ho,hu⟩ := Set.exists_isOpen_lt_of_lt _ r hr
    have hv : IsOpen (f '' Uᶜ)ᶜ := (hf.isClosedMap _ ho.isClosed_compl).isOpen_compl
    refine ⟨(f '' Uᶜ)ᶜ, ?_, hv, ?_⟩
    · rintro y hy ⟨x,hx,rfl⟩
      exact hx (hU hy)
    rw [Measure.map_apply hm hv.measurableSet]
    exact lt_of_le_of_lt (measure_mono fun x hx => by
      by_contra h
      exact hx ⟨x,h,rfl⟩) hu
  exact ⟨Measure.Regular.innerRegular.map hm.aemeasurable
    (fun _ h => h.preimage hf.continuous) (fun _ h => h.image hf.continuous)
    (fun _ h => h.measurableSet)⟩

variable {G D : Type*} [Group G] [Group D] (p : G →* D) (S : Subgroup G) (T : Subgroup D)
  (hst : S ≤ T.comap p)

/-- The induced map on left cosets can have nontrivial fibres. -/
def kpTraceCosetProjection (hle : S ≤ T.comap p) : LeftQuotient S → LeftQuotient T :=
  descend S (fun x => leftQuotientMap T (p x)) fun s x => by
    apply Quotient.sound
    apply QuotientGroup.rightRel_apply.mpr
    rw [map_mul, mul_inv_rev, mul_inv_cancel_left]
    exact T.inv_mem (hle s.property)

variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace D] [IsTopologicalGroup D]
  [LocallyCompactSpace D]

theorem kpTraceCosetProjection_proper (hp : IsProperMap p) (hT : IsClosed (T : Set D))
    (hmap : S.map p = T) : IsProperMap (kpTraceCosetProjection p S T hst) := by
  have := leftQuotient_t2Space T hT
  have := leftQuotient_locallyCompactSpace T
  have hc : Continuous (kpTraceCosetProjection p S T hst) :=
    (leftQuotient_isOpenQuotientMap S).isQuotientMap.continuous_iff.mpr
      ((leftQuotient_isOpenQuotientMap T).continuous.comp hp.continuous)
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hc, fun K hK => ?_⟩
  obtain ⟨L,hL,hl⟩ := exists_isCompact_leftQuotient_lift T hK
  apply ((hp.isCompact_preimage hL).image (leftQuotient_isOpenQuotientMap S).continuous).of_isClosed_subset
    (hK.isClosed.preimage hc)
  intro q hq
  induction q using Quotient.inductionOn with
  | h x =>
    obtain ⟨t,ht,y,hy,he⟩ := hl (p x) hq
    rw [← hmap] at ht
    obtain ⟨s,hs,rfl⟩ := ht
    refine ⟨s⁻¹ * x, ?_, ?_⟩
    · show p (s⁻¹ * x) ∈ L
      rwa [map_mul, map_inv, he, inv_mul_cancel_left]
    · apply Quotient.sound
      apply QuotientGroup.rightRel_apply.mpr
      rwa [mul_inv_rev, inv_inv, mul_inv_cancel_left]

section Transport
variable [MeasurableSpace G] [BorelSpace G] [MeasurableSpace D] [BorelSpace D]
  [MeasurableSpace S] [BorelSpace S] [MeasurableSpace T] [BorelSpace T]
  [MeasurableSpace (LeftQuotient S)] [BorelSpace (LeftQuotient S)]
  [MeasurableSpace (LeftQuotient T)] [BorelSpace (LeftQuotient T)]
  {μG : Measure G} {μD : Measure D} {μS : Measure S} {μT : Measure T}
  [μS.IsMulRightInvariant] [μT.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μT]
  [μT.IsOpenPosMeasure] {νS : Measure (LeftQuotient S)} {νT : Measure (LeftQuotient T)}

/-- Compatible quotient measures are transported even for a noninjective map
of noncompact quotients, provided the subgroup maps onto the target subgroup. -/
theorem kpTraceCosetProjection_measurePreserving (hp : IsProperMap p) (hT : IsClosed (T : Set D))
    (hmap : S.map p = T) (hG : μG.map p = μD) (hS : μS.map (kpTraceSubgroupProjection p S T hst) = μT)
    (hs : IsCompatible S μG μS νS) (ht : IsCompatible T μD μT νT) :
    MeasurePreserving (kpTraceCosetProjection p S T hst) νS νT := by
  have hq := kpTraceCosetProjection_proper p S T hst hp hT hmap
  have := leftQuotient_t2Space T hT
  have := leftQuotient_locallyCompactSpace T
  have : νS.Regular := hs.regular
  have : νT.Regular := ht.regular
  have := regular_map_proper hq νS
  refine ⟨hq.continuous.measurable, ?_⟩
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro φ
  have hφ : Continuous (φ : LeftQuotient T → ℝ) := φ.continuous
  rw [integral_map hq.continuous.measurable.aemeasurable hφ.aestronglyMeasurable]
  exact kpTrace_quotient_integral p S T hst hp hT hG hS hs ht φ
    (fun q => φ (kpTraceCosetProjection p S T hst q)) (fun _ => rfl)


end Transport

section Rational
variable [MeasurableSpace S] [BorelSpace S] [MeasurableSpace T] [BorelSpace T]
open TraceFormula
variable [T2Space D] (Γ : Subgroup G) (Δ : Subgroup D) [DiscreteTopology Γ] [DiscreteTopology Δ]
  [MeasurableSpace (LeftQuotient (Γ.subgroupOf S))] [BorelSpace (LeftQuotient (Γ.subgroupOf S))]
  [MeasurableSpace (LeftQuotient (Δ.subgroupOf T))] [BorelSpace (LeftQuotient (Δ.subgroupOf T))]

/-- The covolumes of the rational intersections agree as extended nonnegative
reals. No compactness or finite covolume assumption is needed. -/
theorem kpTrace_centralizer_covolume (hinj : Set.InjOn p Γ) (hmap : (Γ ⊓ S).map p = Δ ⊓ T)
    (hp : IsProperMap p) (hS : IsClosed (S : Set G)) (hT : IsClosed (T : Set D))
    {mS : Measure S} {mT : Measure T}
    (hμ : mS.map (kpTraceSubgroupProjection p S T hst) = mT)
    {vS : Measure (LeftQuotient (Γ.subgroupOf S))} {vT : Measure (LeftQuotient (Δ.subgroupOf T))}
    (hs : IsCompatible (Γ.subgroupOf S) mS Measure.count vS)
    (ht : IsCompatible (Δ.subgroupOf T) mT Measure.count vT) :
    vS Set.univ = vT Set.univ := by
  have : LocallyCompactSpace T := hT.locallyCompactSpace
  have : DiscreteTopology (Γ.subgroupOf S) := discreteTopology_subgroupOf Γ S
  have : DiscreteTopology (Δ.subgroupOf T) := discreteTopology_subgroupOf Δ T
  have : IsFiniteMeasureOnCompacts (Measure.count : Measure (Δ.subgroupOf T)) :=
    ⟨fun _ hK => Measure.count_apply_lt_top.mpr hK.finite_of_discrete⟩
  have : (Measure.count : Measure (Δ.subgroupOf T)).IsOpenPosMeasure :=
    ⟨fun _ _ hU => Measure.count_ne_zero hU⟩
  let f := kpTraceSubgroupProjection p S T hst
  have he : (Γ.subgroupOf S).map f = Δ.subgroupOf T := by
    ext y
    change (∃ x : S, x.val ∈ Γ ∧ f x = y) ↔ y.val ∈ Δ
    have h : y.val ∈ (Γ ⊓ S).map p ↔ y.val ∈ Δ := by
      rw [hmap, Subgroup.mem_inf, and_iff_left y.property]
    rw [← h]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x.val,⟨hx,x.property⟩,rfl⟩
    · rintro ⟨x,⟨hx,hxS⟩,hx'⟩
      exact ⟨⟨x,hxS⟩,hx,Subtype.ext hx'⟩
  have hle := Subgroup.map_le_iff_le_comap.mp he.le
  have hproper := kpTraceSubgroupProjection_proper p S T hst hp hS
  have hc := kpTrace_map_count p S T hst Γ Δ hinj hmap hle
    ((hproper.continuous.comp continuous_subtype_val).subtype_mk _).measurable
  have hv := kpTraceCosetProjection_measurePreserving f _ _ hle hproper
    Subgroup.isClosed_of_discreteTopology he hμ hc hs ht
  rw [← hv.map_eq, Measure.map_apply hv.measurable MeasurableSet.univ, Set.preimage_univ]

end Rational
end Langlands.KazhdanPatterson
