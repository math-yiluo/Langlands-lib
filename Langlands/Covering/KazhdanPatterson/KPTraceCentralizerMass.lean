import Langlands.Covering.KazhdanPatterson.KPTraceQuotientMeasures
import Langlands.TraceFormula.TwistedOrbitalTermInvariance

/-! # Centralizer masses under projection with a discrete rational subgroup -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open MeasureTheory Langlands.QuotientIntegration Langlands.TraceFormula

variable {G D : Type*} [Group G] [Group D] (p : G →* D) (S : Subgroup G) (T : Subgroup D)
  (hst : S ≤ T.comap p)

section
variable [TopologicalSpace G] [TopologicalSpace D]

/-- The restriction to a closed subgroup remains proper. -/
theorem kpTraceSubgroupProjection_proper (hp : IsProperMap p) (hS : IsClosed (S : Set G)) :
    IsProperMap (kpTraceSubgroupProjection p S T hst) :=
  isProperMap_of_comp_of_inj ((hp.continuous.comp continuous_subtype_val).subtype_mk _)
    continuous_subtype_val (hp.restrict hS) Subtype.val_injective

end

variable (Γ : Subgroup G) (Δ : Subgroup D)
  (hinj : Set.InjOn p Γ) (hmap : (Γ ⊓ S).map p = Δ ⊓ T)

/-- The bijection of rational intersections induced by projection. -/
def kpTraceRationalEquiv (hi : Set.InjOn p Γ) (hm : (Γ ⊓ S).map p = Δ ⊓ T)
    (hle : Γ.subgroupOf S ≤ (Δ.subgroupOf T).comap (kpTraceSubgroupProjection p S T hst)) :
    Γ.subgroupOf S ≃* Δ.subgroupOf T := by
  let f := kpTraceSubgroupProjection (kpTraceSubgroupProjection p S T hst)
    (Γ.subgroupOf S) (Δ.subgroupOf T) hle
  have hf : Function.Bijective f := by
    constructor
    · intro x y he
      exact Subtype.ext (Subtype.ext (hi x.property y.property
        (congrArg (fun z : Δ.subgroupOf T => z.val.val) he)))
    · intro y
      have hy : y.val.val ∈ (Γ ⊓ S).map p := by
        rw [hm]
        exact ⟨y.property, y.val.property⟩
      obtain ⟨x, ⟨hx, hx'⟩, he⟩ := hy
      exact ⟨⟨⟨x, hx'⟩, hx⟩, Subtype.ext (Subtype.ext he)⟩
  exact MulEquiv.ofBijective f hf

include hinj hmap in
/-- If the rational intersections correspond bijectively, their counting measures agree. -/
theorem kpTrace_map_count [MeasurableSpace (Γ.subgroupOf S)] [MeasurableSpace (Δ.subgroupOf T)]
    (hle : Γ.subgroupOf S ≤ (Δ.subgroupOf T).comap (kpTraceSubgroupProjection p S T hst))
    (hc : Measurable (kpTraceSubgroupProjection (kpTraceSubgroupProjection p S T hst)
      (Γ.subgroupOf S) (Δ.subgroupOf T) hle)) :
    Measure.map (kpTraceSubgroupProjection (kpTraceSubgroupProjection p S T hst)
      (Γ.subgroupOf S) (Δ.subgroupOf T) hle) Measure.count = Measure.count := by
  have hf : Function.Bijective (kpTraceSubgroupProjection (kpTraceSubgroupProjection p S T hst)
      (Γ.subgroupOf S) (Δ.subgroupOf T) hle) :=
    (kpTraceRationalEquiv p S T hst Γ Δ hinj hmap hle).bijective
  ext s hs
  rw [Measure.map_apply hc hs, Measure.count_apply (hc hs), Measure.count_apply hs,
    Set.encard_preimage_of_bijective hf]

variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace D] [IsTopologicalGroup D]
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace D] [BorelSpace D]
  [T2Space D] [LocallyCompactSpace D]
  [DiscreteTopology Γ] [DiscreteTopology Δ]
  [MeasurableSpace (LeftQuotient (Γ.subgroupOf S))]
  [MeasurableSpace (LeftQuotient (Δ.subgroupOf T))]
  [CompactSpace (LeftQuotient (Δ.subgroupOf T))]

include hinj hmap in
/-- The real volume factors agree for compatible measures when the target rational
quotient is compact. A kernel of the projection on the full centralizer is allowed. -/
theorem kpTrace_centralizer_mass (hp : IsProperMap p) (hS : IsClosed (S : Set G))
    (hT : IsClosed (T : Set D)) {μS : Measure S} {μT : Measure T}
    (hμ : μS.map (kpTraceSubgroupProjection p S T hst) = μT)
    {νS : Measure (LeftQuotient (Γ.subgroupOf S))} {νT : Measure (LeftQuotient (Δ.subgroupOf T))}
    (hs : IsCompatible (Γ.subgroupOf S) μS Measure.count νS)
    (ht : IsCompatible (Δ.subgroupOf T) μT Measure.count νT) :
    (νS Set.univ).toReal = (νT Set.univ).toReal := by
  have : LocallyCompactSpace T := hT.locallyCompactSpace
  have : DiscreteTopology (Γ.subgroupOf S) := discreteTopology_subgroupOf Γ S
  have : DiscreteTopology (Δ.subgroupOf T) := discreteTopology_subgroupOf Δ T
  have : IsFiniteMeasureOnCompacts (Measure.count : Measure (Δ.subgroupOf T)) :=
    ⟨fun _ hK => Measure.count_apply_lt_top.mpr hK.finite_of_discrete⟩
  have : (Measure.count : Measure (Δ.subgroupOf T)).IsOpenPosMeasure :=
    ⟨fun _ _ hU => Measure.count_ne_zero hU⟩
  have hle : Γ.subgroupOf S ≤ (Δ.subgroupOf T).comap (kpTraceSubgroupProjection p S T hst) := by
    intro x hx
    have he : p x.val ∈ (Γ ⊓ S).map p := ⟨x.val, ⟨hx, x.property⟩, rfl⟩
    rw [hmap] at he
    exact he.1
  have hproper := kpTraceSubgroupProjection_proper p S T hst hp hS
  refine kpTrace_quotient_mass _ _ _ hle hproper Subgroup.isClosed_of_discreteTopology hμ ?_ hs ht
  exact kpTrace_map_count p S T hst Γ Δ hinj hmap hle
    ((hproper.continuous.comp continuous_subtype_val).subtype_mk _).measurable

end Langlands.KazhdanPatterson
