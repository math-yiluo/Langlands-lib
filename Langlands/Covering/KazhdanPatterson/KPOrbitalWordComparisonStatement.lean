import Langlands.Covering.KazhdanPatterson.KPJoinedFactors
import Langlands.Covering.KazhdanPatterson.KPLinearOrbitalWeight
import Langlands.Covering.KazhdanPatterson.KPTraceWeightFamily
import Langlands.Covering.KazhdanPatterson.KPProperWordExpansion
import Langlands.Covering.KazhdanPatterson.KPWordTraceComparisonStatement

/-! # Reduction to a comparison of orbital matches at fixed norm -/

set_option autoImplicit false
set_option maxHeartbeats 4500000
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

/-- Fixed-label Hilbert–Schmidt smoothing and a proper-block expansion of
the signed trace difference on matching finite tests. -/
def KPOrbitalWordComparisonStatement : Prop :=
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
  letI : ∀ p, TopologicalSpace (G p) := fun p => (D p).topology
  letI : ∀ p, MeasurableSpace (G p) := fun _ => borel _
  ∀ (μ : ∀ p, Measure (G p)) [∀ p, (μ p).IsHaarMeasure] (B : Set (Submodule ℂ (Lp ℂ 2 ν))),
    (∀ X ∈ B, IsIrreducibleSubrepresentation (kpL2RightAction ν hν) X) →
    B.Pairwise (fun X Y => X ⟂ Y) → (sSup B).topologicalClosure = discretePart (kpL2RightAction ν hν) →
  let m := leftHaarMeasure K (r+1)
  ∃ (d : KPLinearIndex K r → ℝ) (δ : Submodule ℂ (Lp ℂ 2 ν) → ℝ), ∀ t : ℝ,
    C.traceLevelSmoothing hr h1 V D m ν hν B δ t ∧
    ∀ ft : ∀ p, SchwartzBruhat (G p), (∀ p, IsAntiGenuine (inl (σ p))
      (kpFinitePlaceCoefficientCharacter hζ p.val C.ε.val C.ε.property).val (ft p)) →
    ∀ (a : V → ℝ≥0) (f : ∀ p : V, SchwartzBruhat (M p.val)),
    (∀ p, (μ p).map (projection (σ p)) = a p • kpLinearCompletionHaar e he r p.val ∧
      KPLinearOrbitalMatch (D p) (f p) (ft p)) →
    ∀ g : SmoothCompactKernel K (r+1),
    let T := C.traceTest hr h1 V D m ν hν B δ t μ ft g
    KPProperWordExpansion V r (fun l => kpOrbitalWordScale V n a r *
      kpLinearRestrictedWordTrace V g (kpLinearCompletionTests e he V f) d t l -
      operatorTrace (C.tameWordOperator V hv ϖ hν l ∘L T))

/-- Combine the two infinite-place families and use matching finite tests
to identify the coefficients of both traces. -/
theorem kpWordTraceComparison_of_orbital
    (h : KPOrbitalWordComparisonStatement) : KPWordTraceComparisonStatement := by
  intro K _ _ _ n _ hζ r hr c h1 hc ρ J hJ s hs hcoeff hTor top group hOpen hproj ε hε e he heK
    ν hν hne hfin
  let C : KPTraceCoverData hζ (r+1) c :=
    ⟨hc, ρ, hcoeff, hTor, J, hJ, s, hs, top, group, hOpen, hproj, ⟨ε,hε⟩⟩
  obtain ⟨V₁,hV₁⟩ := h K n hζ r hr c h1 C e he heK ν hν hne
  obtain ⟨V₂,hV₂⟩ := exists_kpTameOutside K n r
  refine ⟨V₁ ∪ V₂, ?_⟩
  intro V hV G D hD μ hμ B hB ho hd I X cls L
  obtain ⟨hv,ϖ,hϖ,hgen⟩ := hV₂ V (Finset.Subset.trans Finset.subset_union_right hV)
  obtain ⟨d,δ,ht⟩ := hV₁ V (Finset.Subset.trans Finset.subset_union_left hV) hv ϖ hϖ D μ B hB ho hd
  let m := leftHaarMeasure K (r+1)
  obtain ⟨Y, _, _, _, τ, Z, hirr, hint, hw⟩ := C.exists_traceWeightFamily hr h1 V D m e hv he ϖ hϖ hν hB ho
  obtain ⟨H, a,b,u, σ,R, hσ,hR,hL,hX⟩ := kpJoinInfiniteFactors e V n r Y τ Z hirr hint
  refine ⟨ArchimedeanGL.borelMeasurableSpace K (r+1),
    ArchimedeanGL.borelMeasurableSpace_borelSpace K (r+1), m, inferInstance,
    H,a,b,u,σ,R,hσ,hR,kpJoinedLabels (n := n) e V d δ, ?_⟩
  intro t ft ha g
  obtain ⟨u,hu⟩ := C.traceTest_spectrum V hv ϖ e hr h1 D m he hϖ hgen ν hν B δ t μ ft g hB ho hd (ht t).1
  obtain ⟨s₀, f, hf, _, hwf⟩ := kpLinearOrbitalWeight e he C.hcoeff V D ε hε hr h1 hv μ ft ha
  obtain ⟨T,q,z,hc⟩ := KPSphericalCuspidalFamily.CoverWordSpectrum.compare_orbital V g e he f d t hr h1 hv s₀ hu
    ((ht t).2 ft ha s₀ f hf g)
  refine ⟨_,_,T,q,z,hc,?_,?_⟩
  · intro i x hl M₀ _ _ π hπ hi
    rw [hX x g]
    exact hw i x hl δ t μ ft g M₀ π hπ hi
  · exact kpLinearMatchedWeight_joined e he V D ε hε (R := R) hL d δ hwf t g

/-- Separating the proper terms recovers the simultaneous expansion. -/
theorem kpInvariantSpectralExpansion_of_orbital
    (h : KPOrbitalWordComparisonStatement) : KPInvariantSpectralExpansionStatement :=
  kpInvariantSpectralExpansion_of_wordTraceComparison (kpWordTraceComparison_of_orbital h)

end Langlands.KazhdanPatterson
