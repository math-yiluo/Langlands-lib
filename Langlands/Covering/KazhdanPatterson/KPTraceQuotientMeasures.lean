import Langlands.Analysis.Local.QuotientCompatibleScaling

/-! # Transport of orbital measures and compact quotient masses along a proper map -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open MeasureTheory Langlands.QuotientIntegration
open scoped CompactlySupported

variable {G D : Type*} [Group G] [Group D] (p : G →* D) (S : Subgroup G) (T : Subgroup D)
  (hst : S ≤ T.comap p)

/-- The restriction of the projection to the two subgroups used in quotient integration. -/
def kpTraceSubgroupProjection (hle : S ≤ T.comap p) : S →* T :=
  (p.comp S.subtype).codRestrict T (fun x => hle x.property)

variable [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace D] [IsTopologicalGroup D] [MeasurableSpace D] [BorelSpace D]
  [LocallyCompactSpace D]
  [MeasurableSpace S] [BorelSpace S] [MeasurableSpace T] [BorelSpace T]
  [MeasurableSpace (LeftQuotient S)] [BorelSpace (LeftQuotient S)]
  [MeasurableSpace (LeftQuotient T)] [BorelSpace (LeftQuotient T)]
  (hp : IsProperMap p) (hT : IsClosed (T : Set D))
  {μG : Measure G} {μD : Measure D} {μS : Measure S} {μT : Measure T}
  [μS.IsMulRightInvariant] [μT.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μT]
  [μT.IsOpenPosMeasure]
  {νS : Measure (LeftQuotient S)} {νT : Measure (LeftQuotient T)}
  (hG : μG.map p = μD) (hS : μS.map (kpTraceSubgroupProjection p S T hst) = μT)
  (hs : IsCompatible S μG μS νS) (ht : IsCompatible T μD μT νT)

omit [BorelSpace (LeftQuotient S)] [BorelSpace (LeftQuotient T)] in
include hp hT hG hS hs ht in
/-- Comparison of quotient integrals for a proper homomorphism taking the
ambient and subgroup measures to their counterparts. -/
theorem kpTrace_quotient_integral (φ : C_c(LeftQuotient T, ℝ)) (ψ : LeftQuotient S → ℝ)
    (he : ∀ x : G, ψ (Quotient.mk _ x) = φ (Quotient.mk _ (p x))) :
    ∫ q, ψ q ∂νS = ∫ q, φ q ∂νT := by
  obtain ⟨f, hf, _⟩ := exists_positiveLifting_of_isMulRightInvariant T hT μT φ
  have htarget : quotientAverageReal T μT f = φ := by
    funext q
    induction q using Quotient.inductionOn with
    | h y => exact hf y
  have hcont : Continuous (kpTraceSubgroupProjection p S T hst) :=
    (hp.continuous.comp continuous_subtype_val).subtype_mk _
  have hsource : quotientAverageReal S μS (f ∘ p) = ψ := by
    funext q
    induction q using Quotient.inductionOn with
    | h x =>
      rw [quotientAverageReal_mk, he, ← hf, ← hS]
      have hc : Continuous (fun t : T => f (t.val * p x)) :=
        f.continuous.comp (continuous_subtype_val.mul continuous_const)
      rw [integral_map hcont.measurable.aemeasurable hc.aestronglyMeasurable]
      simp only [Function.comp_apply, map_mul]
      rfl
  have hc : HasCompactSupport (f ∘ p) :=
    (hp.isCompact_preimage f.hasCompactSupport.isCompact).of_isClosed_subset
      (isClosed_tsupport _) (tsupport_comp_subset_preimage f hp.continuous)
  have hfc : Continuous (f : D → ℝ) := f.continuous
  rw [← hsource, ← htarget, hs.integral_quotientAverageReal _ (hfc.comp hp.continuous) hc,
    ht.integral_quotientAverageReal _ hfc f.hasCompactSupport, ← hG,
    integral_map hp.continuous.measurable.aemeasurable hfc.aestronglyMeasurable]
  rfl

include hp hT hG hS hs ht in
/-- When the projection gives a homeomorphism of quotient spaces it transports
the compatible quotient measures. -/
theorem kpTrace_quotient_measurePreserving (e : LeftQuotient S ≃ₜ LeftQuotient T)
    (he : ∀ x : G, e (Quotient.mk _ x) = Quotient.mk _ (p x)) : MeasurePreserving e νS νT := by
  have := leftQuotient_t2Space T hT
  have := leftQuotient_locallyCompactSpace T
  have : νS.Regular := hs.regular
  have : νT.Regular := ht.regular
  have : (νS.map e).Regular := Measure.Regular.map e
  refine ⟨e.continuous.measurable, ?_⟩
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro φ
  have hφ : Continuous (φ : LeftQuotient T → ℝ) := φ.continuous
  rw [integral_map e.continuous.measurable.aemeasurable hφ.aestronglyMeasurable]
  exact kpTrace_quotient_integral p S T hst hp hT hG hS hs ht φ (fun q => φ (e q))
    (fun x => congrArg φ (he x))

omit [BorelSpace (LeftQuotient S)] [BorelSpace (LeftQuotient T)] in
include hp hT hG hS hs ht in
/-- For compact target quotient the real masses agree even when the map on
quotients has a kernel. -/
theorem kpTrace_quotient_mass [CompactSpace (LeftQuotient T)] :
    (νS Set.univ).toReal = (νT Set.univ).toReal := by
  let φ : C_c(LeftQuotient T, ℝ) :=
    ⟨⟨fun _ => 1, continuous_const⟩, HasCompactSupport.of_compactSpace _⟩
  have he := kpTrace_quotient_integral p S T hst hp hT hG hS hs ht φ (fun _ => 1) (fun _ => rfl)
  change (∫ _ : LeftQuotient S, (1 : ℝ) ∂νS) = ∫ _ : LeftQuotient T, (1 : ℝ) ∂νT at he
  simpa only [integral_const, Measure.real, smul_eq_mul, mul_one] using he

end Langlands.KazhdanPatterson
