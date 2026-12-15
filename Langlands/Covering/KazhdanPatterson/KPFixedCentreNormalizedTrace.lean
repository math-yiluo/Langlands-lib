import Langlands.Covering.KazhdanPatterson.KPFixedCentreSummandBlock
import Langlands.Covering.KazhdanPatterson.KPFixedCentreSplitAction
import Langlands.Covering.KazhdanPatterson.KPFixedCentreFiniteTrace

/-! # A common scale from block traces to central tests -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory
open scoped RestrictedProduct
variable {G P M D : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [LocallyCompactSpace P] [SecondCountableTopology P] [MeasurableSpace P] [BorelSpace P]
  [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [T2Space M]
  [LocallyCompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [MeasurableSpace D] [BorelSpace D]
  (e : G ≃ₜ* P × M) (α : Measure P) [α.IsHaarMeasure] (μ : Measure M) [μ.IsHaarMeasure]
  (β : D →* G) (δ : Measure D) [δ.IsHaarMeasure]
  {Γ : Subgroup M} (t : KPTraceCentralTest Γ)

/-- Use a compact test on the unsplit group as the normalized representative,
retaining all central data of the reference test. -/
def KPTraceCentralTest.normalized (c : ℂ) (k : G → ℂ) (hk : Continuous k)
    (hK : HasCompactSupport k) : KPTraceCentralTest Γ :=
  { t with
    f := kpTraceNormalizedSplit e α c k
    continuous := (kpTraceNormalizedSplit_test e α c hk hK).1
    compact := (kpTraceNormalizedSplit_test e α c hk hK).2 }

variable [t.μ.IsHaarMeasure] [DiscreteTopology (Γ.subgroupOf (Subgroup.center M))]
  {I : Type} {L : I → Type} [∀ i, Group (L i)] {K : ∀ i, Subgroup (L i)}
  (p : (Πʳ i, [L i, K i]) →* M)

set_option maxHeartbeats 1500000 in
/-- For fixed coordinates and measures, the same nonzero scale works for all
representations with the given central character and all supported tests. -/
theorem exists_kpNormalizedTraceScale (hb : Continuous β) (ho : IsOpenMap β)
    (hf : (β.ker : Set D).Finite) (c : ℂ) (hc : c ≠ 0) :
    ∃ d : ℂ, d ≠ 0 ∧
      ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
        (R : M →* (E →L[ℂ] E)), (∀ x, Continuous (fun g => R g x)) →
        (∀ z : Subgroup.center M, ∀ x, R z.val x = (t.ω z : ℂ) • x) →
      ∀ (k : G → ℂ), Continuous k → HasCompactSupport k → (∀ g, g ∉ β.range → k g = 0) →
      ∀ (f : ∀ i, L i → ℂ),
        HasKPTestProduct p (centerAverage t.μ t.ω (kpTraceNormalizedSplit e α c k)) f →
      ∀ a : ℂ, HasKPBlockTrace (fun x => ∫ y, k (β y) • R (e (β y)).2 x ∂δ) a →
        HasKPTraceValue p t R μ f (d * a) := by
  obtain ⟨η,hη,hmap⟩ := exists_kpOpenRangeHaar β δ hb ho hf
  let d := kpSplitActionScale e α μ t η c
  refine ⟨d,kpSplitActionScale_ne_zero e α μ t η hc,?_⟩
  intro E _ _ _ R hR he k hk hK hz f hp a ha
  let s := t.normalized e α c k hk hK
  obtain ⟨T,hT,ht,htr⟩ := ha.smul d
  refine ⟨s,T,rfl,rfl,hp,fun x => ?_,ht,htr⟩
  have he' : ∀ z : Subgroup.center M, ∀ g, R (z.val * g) x = (s.ω z : ℂ) • R g x := by
    intro z g
    rw [map_mul]
    exact he z _
  exact (hT x).trans (s.integral_normalizedSplit e α μ β δ η hb hmap c hk hK hz rfl
    (fun g => R g x) (hR x) he').symm

end Langlands.KazhdanPatterson
