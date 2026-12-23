import Langlands.Covering.KazhdanPatterson.KPApproximateTransferredComparisonStatement
import Langlands.Covering.KazhdanPatterson.KPArchCorrelation
import Langlands.Covering.KazhdanPatterson.KPWordKernelMaps

/-! # Reduction to the mixed trace comparison on single correlations -/

set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option Elab.async false
set_option maxRecDepth 8192
noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Global GeneralLinear Automorphic NumberField IsDedekindDomain KTheory
open GlobalClassFieldTheory.Reciprocity CompletionPadic
open Langlands.Unramified

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
  kpGlobalLiftRationalGroup kpGlobalLiftContinuousGroup kpGlobalLiftSmoothGroup
  kpGlobalLiftFormsGroup kpGlobalLiftStableGroup kpGlobalLiftOperatorGroup

variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {r : ℕ}
open HarmonicAnalysis Classical
open NormalizedTwoCocycle.Extension (projection)

open Langlands.TraceFormula Langlands.Global.ArchimedeanGL Langlands.Analysis.OperatorIdeals
open Langlands.Automorphic.DiscreteHeckeIsolation Langlands.Automorphic.OperatorDeterminantSlice
open GeneralLinearLocalChart
open _root_.CategoryTheory _root_.AlgebraicGeometry
open Langlands.GroupScheme

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

set_option hygiene false in
local notation "M" => fun p : Global.FinitePlace K => GeneralLinear (r + 1) (HeightOneSpectrum.adicAbv K p).Completion

private local instance (p : Global.FinitePlace K) : MeasurableSpace (M p) := borel _
private local instance (p : Global.FinitePlace K) : BorelSpace (M p) := ⟨rfl⟩
private local instance (p : Global.FinitePlace K) : T2Space (M p) := LocalFieldTopology.generalLinear_t2Space _ _
private local instance (p : Global.FinitePlace K) : LocallyCompactSpace (M p) :=
  LocalFieldTopology.generalLinear_locallyCompactSpace _ _
private local instance (p : Global.FinitePlace K) : TotallyDisconnectedSpace (M p) :=
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace _ _
open Langlands.TraceFormula.ArchimedeanUnitary
attribute [local instance] kpLinearFactorsCuspidalComplete
private local instance (p : Global.FinitePlace K) : TotallyDisconnectedSpace
    (PlaceGroupPoints K (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1))
      (CommRingCat.of K)) (.inr p)) := GeneralLinearLocalChart.totallyDisconnectedSpace K r p

private local instance : MeasurableSpace (InfiniteAdelicGL K (r + 1)) :=
  ArchimedeanGL.borelMeasurableSpace K (r + 1)
private local instance : BorelSpace (InfiniteAdelicGL K (r + 1)) :=
  ArchimedeanGL.borelMeasurableSpace_borelSpace K (r + 1)

open Langlands.Analysis
open GeneralLinear.Iwasawa (IsUniformizingElement)
open HarmonicAnalysis.Distribution (IsAntiGenuine)
open NormalizedTwoCocycle.Extension (inl)
open scoped NNReal _root_.InnerProductSpace

open Langlands.Global.AdelicGroupPoints

/-- A cuspidal index supplies a normalized trace for a label on which no
particular trace value is prescribed. -/
theorem kpLinearInfiniteOperator_normalized
    (S : KPLinearIndex K r) : KPNormalizedArchTrace (fun g => operatorTrace (kpLinearInfiniteOperator S g)) :=
  KPRealizedArchTrace.normalized ⟨(kpLinearFactors S).H, inferInstance, inferInstance, inferInstance,
    kpLinearInfiniteRepresentation S, kpLinearInfiniteOperator S,
    kpLinearInfiniteRepresentation_irreducible S, kpLinearInfiniteOperator_integrated S, fun _ => rfl⟩

/-- Require a mixed word identity on correlations. For one chosen ordinary
index at a time prescribe its trace by a normalized combination. -/
def KPCorrelationComparisonStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (r : ℕ) (hr : 0 < r) (c : ℤ)
    (h1 : KPMezoAssumptionOne n (r + 1) c) (C : KPTraceCoverData hζ (r+1) c)
    (e : ∀ p : Global.FinitePlace K, FiniteCompletion K p ≃+* (HeightOneSpectrum.adicAbv K p).Completion)
    (he : ∀ p, Continuous (e p) ∧ Continuous (e p).symm),
    (∀ p (x : K), e p (algebraMap K (FiniteCompletion K p) x) =
      algebraMap K (HeightOneSpectrum.adicAbv K p).Completion x) →
  letI := C.topology
  ∀ (ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift))
    (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν), ν ≠ 0 →
    ∀ [IsFiniteMeasure ν],
  ∃ V₀ : Finset (Global.FinitePlace K), ∀ V : Finset (Global.FinitePlace K), V₀ ⊆ V →
  ∀ (hv : ∀ w : {v // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈
        kpNumberFieldTamePlaces (K := K) n)
    (ϖ : ∀ w : {v // v ∉ V}, (HeightOneSpectrum.adicAbv K w.val).Completionˣ),
    (∀ w : {v // v ∉ V}, IsUniformizingElement
      (ValuativeRel.valuation (HeightOneSpectrum.adicAbv K w.val).Completion) (ϖ w)) →
  let σ := fun p : V => kpFinitePlaceTwistedCocycle hζ p.val c C.hc C.ρ
  let G := fun p : V => (σ p).Extension
  ∀ D : ∀ p, LocalSplitData (projection (σ p)),
  (∀ p : V, @IsHomeomorph _ _ _ (D p).topology
    ((WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ p.val c C.hc C.ρ C.hJ C.s C.hs).trans
      (kpFinitePlaceTwistedCoverEquiv hζ p.val c C.hc C.ρ).symm)) →
  letI : ∀ p, TopologicalSpace (G p) := fun p => (D p).topology
  letI : ∀ p, MeasurableSpace (G p) := fun _ => borel _
  ∀ (μ : ∀ p, Measure (G p)) [∀ p, (μ p).IsHaarMeasure] (B : Set (Submodule ℂ (Lp ℂ 2 ν))),
    (∀ X ∈ B, IsIrreducibleSubrepresentation (kpL2RightAction ν hν) X) →
    B.Pairwise (fun X Y => X ⟂ Y) → (sSup B).topologicalClosure = discretePart (kpL2RightAction ν hν) →
  let m := leftHaarMeasure K (r+1)
  let I := KPSphericalCuspidalFamily n r e V
  ∃ (d : KPLinearIndex K r → ℝ) (δ : Submodule ℂ (Lp ℂ 2 ν) → ℝ),
    C.TraceCentralLabels ν hν B δ ∧ ∀ t : ℝ,
    ∀ ft : ∀ p, SchwartzBruhat (G p), (∀ p, IsAntiGenuine (inl (σ p))
      (kpFinitePlaceCoefficientCharacter hζ p.val C.ε.val C.ε.property).val (ft p)) →
    ∀ (a : V → ℝ≥0) (f : ∀ p : V, SchwartzBruhat (M p.val)),
    (∀ p, (μ p).map (projection (σ p)) = a p • kpLinearCompletionHaar e he r p.val ∧
      KPLinearOrbitalMatch (D p) (f p) (ft p)) →
    let P := fun s k : SmoothCompactKernel K (r+1) =>
      let T := C.traceTest hr h1 V D m ν hν B δ t μ ft (correlation m s)
      KPMixedBlockIdentity hζ c V r (kpOrbitalWordScale V n a r)
        (kpLinearRestrictedWordTrace V k (kpLinearCompletionTests e he V f) d t)
        (fun l => operatorTrace (C.tameWordOperator V hv ϖ hν l ∘L T))
    (∀ s, ∃ k, P s k) ∧ ∀ i : I, d i.linearIndex = t →
      ∃ φ, KPNormalizedArchTrace (K := K) (r := r) φ ∧ ∀ s, ∃ k, P s k ∧
        operatorTrace (kpLinearInfiniteOperator i.linearIndex k) = φ (correlation m s)

/-- For lower ranks, discard the diffuse part on each correlation, then
extend the ordinary matching tests by linear combination. -/
theorem KPCorrelationComparisonStatement.comparison
    (h : KPCorrelationComparisonStatement) {n : ℕ} [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (c : ℤ)
    (e : ∀ p : Global.FinitePlace K, FiniteCompletion K p ≃+* (HeightOneSpectrum.adicAbv K p).Completion)
    (he : ∀ p, Continuous (e p) ∧ Continuous (e p).symm)
    (heK : ∀ p (x : K), e p (algebraMap K (FiniteCompletion K p) x) =
      algebraMap K (HeightOneSpectrum.adicAbv K p).Completion x) :
    KPGenuineBlockComparison hζ c := by
  intro r hr h1 C
  let := C.topology
  intro ν hν hne hfin B hB ho hd
  obtain ⟨V₀,hV₀⟩ := h K n hζ r hr c h1 C e he heK ν hν hne
  refine ⟨V₀, ?_⟩
  intro V hV hv ϖ hϖ
  let σ := fun v : V => kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ
  let G := fun v => (σ v).Extension
  let D := fun v : V => (C.exists_twistedSplitting v.val).some
  let : ∀ v, TopologicalSpace (G v) := fun v => (D v).topology
  have : ∀ v, IsTopologicalGroup (G v) := fun v => (D v).isTopologicalGroup
  have : ∀ v, T2Space (G v) := fun v => (D v).t2Space
  have : ∀ v, LocallyCompactSpace (G v) := fun v => (D v).locallyCompactSpace
  let : ∀ v, MeasurableSpace (G v) := fun _ => borel _
  have : ∀ v, BorelSpace (G v) := fun _ => ⟨rfl⟩
  let μ : ∀ v, Measure (G v) := fun _ => Measure.haar
  obtain ⟨d,δ,hδ,ht⟩ := hV₀ V hV hv ϖ hϖ D (fun v => C.isHomeomorph_twisted v.val (D v))
    μ B hB ho hd
  refine ⟨D,μ,inferInstance,δ,hδ,?_⟩
  intro t ft ha g
  obtain ⟨a,f,hf,_,_⟩ := kpLinearOrbitalWeight e he C.hcoeff V D C.ε.val C.ε.property hr h1 hv μ ft ha
  let L := kpLinearWordMap V (kpLinearCompletionTests e he V f) d t
  let T := C.traceTestWordMap V hv ϖ hr h1 D ν hν B δ t μ ft hne hδ
  let a₀ := kpOrbitalWordScale V n a r
  have hcorr (s : SmoothCompactKernel K (r+1)) :
      ∃ k, KPGenuineBlockIdentity hζ c V r a₀ (L k) (T (correlation (leftHaarMeasure K (r+1)) s)) := by
    obtain ⟨k,hk⟩ := (ht t ft ha a f hf).1 s
    exact ⟨k,hk.discrete (kpLinearRestrictedWordTrace_atomic V k (kpLinearCompletionTests e he V f) d t)
      (C.traceTest_atomic V hv ϖ hr h1 D ν hν B δ t μ ft _ hne hB ho hd hδ)⟩
  obtain ⟨k,hk⟩ := KPGenuineBlockIdentity.of_correlations L T hcorr g
  exact ⟨k,kpLinearCompletionTests e he V f,d,t,a₀,hk⟩

/-- The covering traces on a lift fibre and the prescribed ordinary
trace on the selected index can be approximated simultaneously. -/
theorem KPCorrelationComparisonStatement.approximate (h : KPCorrelationComparisonStatement) :
    KPApproximateTransferredComparisonStatement := by
  intro K _ _ _ n _ hζ r hr c h1 C e he heK
  refine ⟨h.comparison hζ c e he heK, ?_⟩
  intro ν hν hne hfin
  obtain ⟨V₀,hV₀⟩ := h K n hζ r hr c h1 C e he heK ν hν hne
  refine ⟨V₀, ?_⟩
  intro V hV hv ϖ hϖ σ G D hD μ hμ B hB ho hd m I i Y
  obtain ⟨d,δ,hδ,ht⟩ := hV₀ V hV hv ϖ hϖ D hD μ B hB ho hd
  refine ⟨d,δ,hδ,?_⟩
  intro t ft ha a f hf
  obtain ⟨H, _, _, _, τ, Z, hirr, hint, hw⟩ := C.exists_traceWeightFamily hr h1 V D m e hv he ϖ hϖ hν hB ho
  let χ := fun x : Y => fun g => operatorTrace (Z x.val g)
  have hχ (x : Y) : KPRealizedArchTrace (χ x) :=
    ⟨H x.val, inferInstance, inferInstance, inferInstance, τ x.val, Z x.val,
      hirr x.val, hint x.val, fun _ => rfl⟩
  specialize ht t ft ha a f hf
  extract_lets P at ht
  have hφ : ∃ φ, KPNormalizedArchTrace (K := K) (r := r) φ ∧ ∀ s, ∃ k, P s k ∧
      (d i.linearIndex = t → operatorTrace (kpLinearInfiniteOperator i.linearIndex k) = φ (correlation m s)) := by
    by_cases hi : d i.linearIndex = t
    · obtain ⟨φ,hφ,hs⟩ := ht.2 i hi
      refine ⟨φ,hφ,fun s => ?_⟩
      obtain ⟨k,hk,heq⟩ := hs s
      exact ⟨k,hk,fun _ => heq⟩
    · refine ⟨_,kpLinearInfiniteOperator_normalized i.linearIndex,fun s => ?_⟩
      obtain ⟨k,hk⟩ := ht.1 s
      exact ⟨k,hk,fun h => (hi h).elim⟩
  obtain ⟨φ,hφ,hk⟩ := hφ
  refine closure_mono ?_ (hφ.approximate hχ)
  rintro z ⟨s,hpos,hz,heq⟩
  obtain ⟨k,hm,he'⟩ := hk s
  exact ⟨correlation m s,k,fun x _ => hpos x,
    fun x => ⟨χ x,hw i x.val x.property,fun _ => hz x⟩,fun hi => (he' hi).trans heq,hm⟩

theorem kpInvariantSpectralExpansion_of_correlationComparison (h : KPCorrelationComparisonStatement) :
    KPInvariantSpectralExpansionStatement :=
  kpInvariantSpectralExpansion_of_approximateTransferredComparison h.approximate

end Langlands.KazhdanPatterson
