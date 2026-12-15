import Langlands.Covering.KazhdanPatterson.KPTraceHeckeProductIntegral
import Langlands.Covering.KazhdanPatterson.KPTraceTensorOperator
import Langlands.Analysis.TraceClassIdealProof

/-! # Trace of a covering tensor with spherical insertions -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory MeasureTheory.Measure Filter Global HarmonicAnalysis KTheory
open NormalizedTwoCocycle.Extension (projection)
open scoped NNReal Classical
attribute [local instance] trivialCoefficientAction

variable {W : Type} {G : W → Type} [∀ w, Group (G w)] [∀ w, TopologicalSpace (G w)]
  [∀ w, IsTopologicalGroup (G w)] [∀ w, MeasurableSpace (G w)] [∀ w, BorelSpace (G w)]
  [∀ w, SecondCountableTopology (G w)] (ν : ∀ w, Measure (G w)) [∀ w, (ν w).IsHaarMeasure]
  (U : ∀ w, OpenSubgroup (G w)) (hU : ∀ w, IsCompact (U w : Set (G w)))
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type}
  [CommGroup A] [Finite A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  {σ : RationalGL K r →* D.cocycle.Extension}
  (hσ : ∀ g, kpNumberFieldAdelicProjection D (σ g) = AdelicGL.rational K r g)
  {δ : Measure (KPAutomorphicQuotient D σ)} (hδ : IsKPQuotientRightInvariant D σ δ)
  [IsFiniteMeasure δ] (hr : r ≠ 0) (hA : ∀ a : A, a ^ n = 1)
private local instance splitMeasurable : MeasurableSpace ℝ≥0ˣ := borel _
private local instance : TopologicalSpace D.cocycle.Extension := D.adelicTopology
local notation "H" => Lp ℂ 2 δ
local notation "E" => D.cocycle.Extension
local notation "M" => D.cocycle.Extension ⧸ kpSplitCentreLift D
local notation "R" => kpSplitCentreQuotientAction D δ hδ
local notation "d" => kpTraceCoverSplit D hOpen hπ hr hA
variable [∀ w, T2Space (G w)] [∀ w, LocallyCompactSpace (G w)]
    {m : ℕ}
    (F : ∀ w, Fin (m + 2) → Hecke.HeckeAlgebra.Corner (ν w) (U w) (hU w))
local notation "L" => W × Fin (m + 2) × Bool
open TraceFormula QuotientIntegration Analysis Analysis.OperatorIdeals
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace
local notation "Γ" => kpSplitCentreRationalSubgroup D σ

/-- The covering factors after convolution at the places of an ordered word. -/
def kpTraceCoverInsert
    (i : W → KTheory.NumberFieldPlace K) (p : ∀ w, G w → (D.localCocycle (i w)).Extension)
    (l : List L) (u : ∀ v, (D.localCocycle v).Extension → ℂ) :
    ∀ v, (D.localCocycle v).Extension → ℂ :=
  kpTraceInsertWordAt (fun t : L => ν t.1) (fun t => i t.1)
    (fun t => p t.1) (fun t => ⇑(kpTraceWordTest ν U hU F t)) l u

omit [Finite A] in
include hOpen in
private theorem cover_integral_trace (hne : δ ≠ 0)
    [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M] [DiscreteTopology Γ]
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    {k : M → ℂ} {T : H →L[ℂ] H} (hT : ∀ x, T x = ∫ g, k g • R g x ∂μ)
    (ht : IsTraceClass T) :
    letI := D.adelic_isTopologicalGroup hOpen
    kpTraceOperatorTrace Γ μ k (operatorTrace T) := by
  let := D.adelic_isTopologicalGroup hOpen
  obtain ⟨ρ,hρ,I,hI⟩ := exists_kpSplitCentreQuotient_intertwiner D σ hOpen δ hδ hne μ
  refine ⟨ρ,hρ,isometryConj I.symm T,?_,isTraceClass_isometryConj I.symm T ht,
    operatorTrace_isometryConj I.symm T ht⟩
  intro x
  change I.symm (T (I x)) = _
  rw [hT]
  refine (I.symm.toLinearIsometry.integral_comp_comm _).symm.trans ?_
  apply integral_congr_ae
  filter_upwards with g
  change I.symm (k g • R g (I x)) = _
  rw [map_smul,← hI,I.symm_apply_apply]

include hσ in
theorem kpTraceCoverInsert.trace (hne : δ ≠ 0)
    (i : W → KTheory.NumberFieldPlace K) (p : ∀ w, G w → (D.localCocycle (i w)).Extension)
    (j : ∀ w, G w →* E) (hj : ∀ w, Continuous (j w))
    (he : ∀ w, ⇑(j w) = D.localEmbedding (i w) ∘ p w)
    (hc : ∀ w x, Continuous fun g => kpL2RightAction δ hδ (j w g) x)
    {ε : A →* ℂˣ} {a₀ : ∀ v, GeneralLinear r (KTheory.placeCompletion K v) → ℂ}
    {u : ∀ v, (D.localCocycle v).Extension → ℂ} (hu : kpTraceTensorFactors D ε a₀ u)
    (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure] (c : ℂ) [DiscreteTopology Γ]
    [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    [MeasurableSpace (Subgroup.center M)] [BorelSpace (Subgroup.center M)]
    (ρ : Measure (Subgroup.center M)) [IsFiniteMeasureOnCompacts ρ]
    {ψ : Subgroup.center M →* ℂˣ} (hψ : Continuous ψ) {a : Subgroup.center M → ℂ}
    {Λ : Subgroup (Subgroup.center M)} (ha : kpTraceCutoff Λ a)
    {η : Subgroup.center E →* ℂˣ} {Y : M → ℂ} {T : H →L[ℂ] H}
    (hT : kpTraceTensorOperator D σ hδ η ε μ Y (kpTraceSplitCut d α c ρ ψ a (D.restrictedTensor u)) T)
    (l : List L) :
    letI := D.adelic_isTopologicalGroup hOpen
    kpTraceOperatorTrace Γ μ (kpTraceSplitCut d α c ρ ψ a
      (D.restrictedTensor (kpTraceCoverInsert ν U hU D F i p l u)))
      (operatorTrace (kpDiscreteWordOperator (G := G) hδ ν j hc U hU F l ∘L T)) := by
  let := D.adelic_isTopologicalGroup hOpen
  have h := hu.restrictedCover D hOpen hπ
  refine cover_integral_trace D hOpen hδ hne μ (fun x => ?_) (isTraceClass_postcomp T _ hT.2.1)
  exact kpHeckeProduct.integral (W := L) (G := fun t => G t.1) (fun t => ν t.1)
    (fun t => U t.1) (fun t => hU t.1)
    (fun t => if t.2.2 then star (F t.1 t.2.1) else F t.1 t.2.1)
    D hOpen hπ hσ hδ hr hA (fun t => i t.1) (fun t => p t.1) (fun t => j t.1)
    (fun t => hj t.1) (fun t => he t.1) (fun t => hc t.1) hu.2.2.2.1 h.cont h.compact α c μ ρ hψ ha hT.1 l x
end Langlands.KazhdanPatterson
