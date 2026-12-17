import Langlands.Covering.KazhdanPatterson.KPMixedBlockIdentity

/-! # Mixed comparison for the matched quotient tests -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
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

theorem kpLinearRestrictedWordTrace_atomic (V : Finset (Global.FinitePlace K))
    (g : SmoothCompactKernel K (r+1))
    (f : ∀ v : Global.FinitePlace K, SchwartzBruhat (PlaceGroupPoints K
        (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)) (.inr v)))
    (d : KPLinearIndex K r → ℝ) (t : ℝ) :
    KPAtomicWordExpansion V r (kpLinearRestrictedWordTrace V g f d t) :=
  ⟨PositiveRankCuspidalClass K, kpLinearRestrictedWeight V g f d t, kpLinearParameters r V,
    kpLinearRestrictedWeight_bound V g f d t, kpLinearRestrictedWordTrace_hasSum V g f d t⟩

namespace KPTraceCoverData

variable {n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} {c : ℤ}
    (C : KPTraceCoverData hζ (r+1) c) (V : Finset (Global.FinitePlace K))
    (hv : ∀ w : {v // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈
        kpNumberFieldTamePlaces (K := K) n)
    (ϖ : ∀ w : {v // v ∉ V}, (HeightOneSpectrum.adicAbv K w.val).Completionˣ)
    (hr : 0 < r) (h1 : KPMezoAssumptionOne n (r+1) c)
    (D : ∀ v : V, LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ)))
set_option quotPrecheck false
local notation "W" => {v // v ∉ V}
local notation "σ₀" => fun w : W => kpFinitePlaceTwistedCocycle hζ w.val c C.hc C.ρ
local notation "Gv" => fun v : V => (kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ).Extension

omit [CompactSpace (AdeleQuotient K)] in
/-- Atomicity for the actual covering trace follows from labelled smoothing
and the discrete word trace. No identification of lift fibres is used here. -/
theorem traceTest_atomic :
    letI := C.topology
    letI : ∀ v, TopologicalSpace ((Gv) v) := fun v => (D v).topology
    letI : ∀ v, MeasurableSpace ((Gv) v) := fun _ => borel _
    ∀ (ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift))
      (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
      (B : Set (Submodule ℂ (Lp ℂ 2 ν))) (δ : Submodule ℂ (Lp ℂ 2 ν) → ℝ) (t : ℝ)
      (μ : ∀ v, Measure ((Gv) v)) [∀ v, (μ v).IsHaarMeasure]
      (ft : ∀ v, SchwartzBruhat ((Gv) v)) (g : SmoothCompactKernel K (r+1)),
    let π := kpL2RightAction ν hν
    ν ≠ 0 → (∀ X ∈ B, IsIrreducibleSubrepresentation π X) →
    B.Pairwise (fun X Y => X ⟂ Y) → (sSup B).topologicalClosure = discretePart π →
    C.TraceCentralLabels ν hν B δ →
    let T := C.traceTest hr h1 V D (leftHaarMeasure K (r+1)) ν hν B δ t μ ft g
    KPAtomicWordExpansion V r (fun l => operatorTrace (C.tameWordOperator V hv ϖ hν l ∘L T)) := by
  let := C.topology
  let : ∀ v, TopologicalSpace ((Gv) v) := fun v => (D v).topology
  let : ∀ v, MeasurableSpace ((Gv) v) := fun _ => borel _
  intro ν hν hfin B δ t μ hμ ft g π hne hB ho hd hl T
  let m := leftHaarMeasure K (r+1)
  have hs := C.traceLevelSmoothing_of_centralLabels hr h1 V D m hv ν hν B δ hne hl t
  have hT := C.traceTest_traceClass hr h1 V D m ν hν B δ t μ ft g hs
  obtain ⟨hd', hg, hf⟩ := C.traceTest_range hr h1 V D m hv ν hν B δ t μ ft g
  let G := fun w : W => ((σ₀) w).Extension
  let S := fun w : W => C.tameSplit w.val (hv w)
  let : ∀ w, TopologicalSpace (G w) := fun w => (S w).topology
  have : ∀ w, IsTopologicalGroup (G w) := fun w => (S w).isTopologicalGroup
  have : ∀ w, T2Space (G w) := fun w => (S w).t2Space
  have : ∀ w, LocallyCompactSpace (G w) := fun w => (S w).locallyCompactSpace
  have : ∀ w, SecondCountableTopology (G w) := fun w => localSplit_secondCountableTopology ((σ₀) w) (S w)
  let : ∀ w, MeasurableSpace (G w) := fun _ => borel _
  have : ∀ w, BorelSpace (G w) := fun _ => ⟨rfl⟩
  let μ₀ : ∀ w, Measure (G w) := fun _ => Measure.haar
  obtain ⟨hb, hw⟩ := C.tameWordTrace V hv hν μ₀ ϖ hB ho hd hT hd' hg hf
  exact ⟨_,kpDiscreteTraceWeight B T,C.tameSystem V hv ϖ hν,
    fun w i => ⟨_,fun Y hY => hb Y hY w i⟩,hw⟩

end KPTraceCoverData

/-- Comparison with simultaneous tests at infinity and separate integral
contributions at a common good place for each pair of matched tests. -/
def KPMixedTransferredComparisonStatement : Prop :=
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
  ∃ (d : KPLinearIndex K r → ℝ) (δ : Submodule ℂ (Lp ℂ 2 ν) → ℝ)
    (χ : I → SmoothCompactKernel K (r+1) → ℂ),
    C.TraceCentralLabels ν hν B δ ∧ (∀ i, KPRealizedArchTrace (χ i)) ∧ ∀ t : ℝ,
    ∀ ft : ∀ p, SchwartzBruhat (G p), (∀ p, IsAntiGenuine (inl (σ p))
      (kpFinitePlaceCoefficientCharacter hζ p.val C.ε.val C.ε.property).val (ft p)) →
    ∀ (a : V → ℝ≥0) (f : ∀ p : V, SchwartzBruhat (M p.val)),
    (∀ p, (μ p).map (projection (σ p)) = a p • kpLinearCompletionHaar e he r p.val ∧
      KPLinearOrbitalMatch (D p) (f p) (ft p)) →
    ∀ g : SmoothCompactKernel K (r+1),
    let T := C.traceTest hr h1 V D m ν hν B δ t μ ft g
    ∃ g' : SmoothCompactKernel K (r+1),
      (∀ i : I, d i.linearIndex = t → operatorTrace (kpLinearInfiniteOperator i.linearIndex g') = χ i g) ∧
      KPMixedBlockIdentity hζ c V r (kpOrbitalWordScale V n a r)
        (kpLinearRestrictedWordTrace V g' (kpLinearCompletionTests e he V f) d t)
        (fun l => operatorTrace (C.tameWordOperator V hv ϖ hν l ∘L T))

/-- The two principal word functions are atomic, so the integral terms
drop out before the lower-rank induction. -/
theorem KPMixedTransferredComparisonStatement.discrete
    (h : KPMixedTransferredComparisonStatement) : KPGenuineTransferredComparisonStatement := by
  intro K _ _ _ n _ hζ r hr c h1 C e he heK ν hν hne hfin
  obtain ⟨V₀,hV₀⟩ := h K n hζ r hr c h1 C e he heK ν hν hne
  refine ⟨V₀, ?_⟩
  intro V hV hv ϖ hϖ σ G D hD μ hμ B hB ho hd m I
  obtain ⟨d,δ,χ,hδ,hχ,ht⟩ := hV₀ V hV hv ϖ hϖ D hD μ B hB ho hd
  refine ⟨d,δ,χ,hδ,hχ,?_⟩
  intro t ft ha a f hf g T
  obtain ⟨g',hg',hs⟩ := ht t ft ha a f hf g
  exact ⟨g',hg',hs.discrete
    (kpLinearRestrictedWordTrace_atomic V g' (kpLinearCompletionTests e he V f) d t)
    (C.traceTest_atomic V hv ϖ hr h1 D ν hν B δ t μ ft g hne hB ho hd hδ)⟩

theorem kpInvariantSpectralExpansion_of_mixedTransferredComparison
    (h : KPMixedTransferredComparisonStatement) : KPInvariantSpectralExpansionStatement :=
  kpInvariantSpectralExpansion_of_genuineTransferredComparison h.discrete

end Langlands.KazhdanPatterson
