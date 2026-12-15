import Langlands.Covering.KazhdanPatterson.KPTraceWeightFactor
import Langlands.Covering.KazhdanPatterson.KPTraceTestSpectrum

/-! # Simultaneous archimedean factors on all covering lift fibres -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson.KPTraceCoverData


open _root_.MeasureTheory Langlands.Global NumberField IsDedekindDomain KTheory
open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.Global.ArchimedeanGL
open Langlands.TraceFormula.ArchimedeanUnitary Langlands.HarmonicAnalysis
open GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open scoped Classical RestrictedProduct

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
  (hr : 0 < r) (h1 : KPMezoAssumptionOne n (r+1) c)
  (V : Finset (HeightOneSpectrum (𝓞 K)))
variable (D : ∀ v : V, LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ)))

local notation "Q" => KPAutomorphicQuotient C.datum C.rationalLift
variable [MeasurableSpace (InfiniteAdelicGL K (r+1))] [BorelSpace (InfiniteAdelicGL K (r+1))]
  (m : Measure (InfiniteAdelicGL K (r+1))) [m.IsHaarMeasure]

open GeneralLinear.Iwasawa (IsUniformizingElement)
open scoped _root_.InnerProductSpace

local notation "A" => InfiniteAdelicGL K (r+1)
local notation "Test" => SmoothCompactKernel K (r+1)

omit [NumberField K] [MeasurableSpace (InfiniteAdelicGL K (r+1))] [BorelSpace (InfiniteAdelicGL K (r+1))] in
private theorem trivial_irreducible :
    IsIrreducibleUnitaryRepresentation (1 : A →* (ℂ →L[ℂ] ℂ)) := by
  refine ⟨⟨continuous_snd, fun _ _ _ => rfl⟩, inferInstance, ?_⟩
  exact fun M _ _ => IsSimpleOrder.eq_bot_or_eq_top M

variable [CompactSpace (AdeleQuotient K)]
  (e : ∀ w : HeightOneSpectrum (𝓞 K),
    FiniteCompletion K w ≃+* (HeightOneSpectrum.adicAbv K w).Completion)

local notation "I" => KPSphericalCuspidalFamily n r e V

/-- The selected genuine summands lifting a spherical cuspidal class outside `V`. -/
def TraceLift :
    letI := C.topology
    ∀ {ν : Measure Q} (_hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν),
    Set (Submodule ℂ (Lp ℂ 2 ν)) → I → Submodule ℂ (Lp ℂ 2 ν) → Prop := by
  let := C.topology
  intro ν hν B i X
  exact X ∈ B ∧ IsKPDiscreteAutomorphicRepresentation ν hν C.ε.val X ∧
    ∀ v ∉ V, IsKPFinitePlaceGlobalLift hζ v c C.hc C.ρ C.hJ C.s C.hs C.ε.val C.ε.property e ν hν i.val.1 X

/-- Simultaneous choice of the factors, with a weight prescription only on
lift fibres. The choice is independent of every test and label. -/
theorem exists_traceWeightFamily
    (hv : ∀ w : {u // u ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈
      kpNumberFieldTamePlaces (K := K) n)
    (he : ∀ w, Continuous (e w) ∧ Continuous (e w).symm)
    (ϖ : ∀ w : {u // u ∉ V}, (HeightOneSpectrum.adicAbv K w.val).Completionˣ)
    (hϖ : ∀ w : {u // u ∉ V}, IsUniformizingElement
      (ValuativeRel.valuation (HeightOneSpectrum.adicAbv K w.val).Completion) (ϖ w)) :
    letI := C.topology
    ∀ {ν : Measure Q} (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
      {B : Set (Submodule ℂ (Lp ℂ 2 ν))},
    (∀ Y ∈ B, IsIrreducibleSubrepresentation (kpL2RightAction ν hν) Y) →
    B.Pairwise (fun X Y => X ⟂ Y) →
    let X := Submodule ℂ (Lp ℂ 2 ν)
    ∃ (H : X → Type) (_ : ∀ x, NormedAddCommGroup (H x)) (_ : ∀ x, InnerProductSpace ℂ (H x))
      (_ : ∀ x, CompleteSpace (H x)) (τ : ∀ x, A →* (H x →L[ℂ] H x))
      (Z : ∀ x, Test → (H x →L[ℂ] H x)),
      (∀ x, IsIrreducibleUnitaryRepresentation (τ x)) ∧ (∀ x g, IsIntegratedOperator m (τ x) g (Z x g)) ∧
      ∀ i x, C.TraceLift V e hν B i x →
        C.TraceWeightFactor hr h1 V D m hν B x (fun g => operatorTrace (Z x g)) := by
  let := C.topology
  intro ν hν hfin B hB ho X
  have aux (x : X) : ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
      (_ : CompleteSpace E) (τ : A →* (E →L[ℂ] E)) (Z : Test → (E →L[ℂ] E)),
      IsIrreducibleUnitaryRepresentation τ ∧ (∀ g, IsIntegratedOperator m τ g (Z g)) ∧
      ∀ i, C.TraceLift V e hν B i x →
        C.TraceWeightFactor hr h1 V D m hν B x (fun g => operatorTrace (Z g)) := by
    by_cases h : ∃ i, C.TraceLift V e hν B i x
    · obtain ⟨i, hx, hg, hl⟩ := h
      obtain ⟨E, a, b, d, τ, Z, ht, hz, hw⟩ := C.exists_traceWeightFactor hr h1 V D m hν hB ho hx hg
        (C.outsideLine_cuspidal e hr h1 i hv he ϖ hϖ hν hl)
      exact ⟨E, a, b, d, τ, Z, ht, hz, fun _ _ => hw⟩
    · have hτ := trivial_irreducible (K := K) (r := r)
      exact ⟨ℂ, inferInstance, inferInstance, inferInstance, 1, integratedKernel m _ hτ.1,
        hτ, integratedKernel_isIntegratedOperator m _ hτ.1, fun i hi => (h ⟨i, hi⟩).elim⟩
  choose H a b d τ Z h using aux
  exact ⟨H, a, b, d, τ, Z, fun x => (h x).1, fun x => (h x).2.1, fun i x => (h x).2.2 i⟩

end Langlands.KazhdanPatterson.KPTraceCoverData
