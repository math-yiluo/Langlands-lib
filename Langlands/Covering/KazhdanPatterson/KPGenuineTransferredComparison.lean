import Langlands.Covering.KazhdanPatterson.KPGenuineBlockSystem
import Langlands.Covering.KazhdanPatterson.KPTransferredBlockComparisonStatement

/-! # Extracting the block induction from matched comparisons -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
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

/-- The discrepancy between the scaled linear cuspidal trace and the
genuine discrete trace consists of proper block contributions. -/
def KPGenuineBlockIdentity {n : ℕ} [NeZero n] (hζ : (primitiveRoots n K).Nonempty) (c : ℤ)
    (V : Finset (Global.FinitePlace K)) (r : ℕ) (a : ℂ)
    (L T : List ({v // v ∉ V} × Fin (r+2) × Bool) → ℂ) : Prop :=
  KPBlockWordExpansion (KPGenuineBlockSystem hζ c) V r (fun l => a * L l - T l)

/-- The matched comparison with corrections in proper ordinary products
or genuine discrete blocks. No prior induction on those blocks is required. -/
def KPGenuineTransferredComparisonStatement : Prop :=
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
      KPGenuineBlockIdentity hζ c V r (kpOrbitalWordScale V n a r)
        (kpLinearRestrictedWordTrace V g' (kpLinearCompletionTests e he V f) d t)
        (fun l => operatorTrace (C.tameWordOperator V hv ϖ hν l ∘L T))

/-- Choose a splitting, Haar measure and matching finite tests at each
selected place. Forget the extra archimedean prescription in the result. -/
theorem KPGenuineTransferredComparisonStatement.comparison
    (h : KPGenuineTransferredComparisonStatement) {n : ℕ} [NeZero n]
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
  obtain ⟨d,δ,χ,hδ,_,ht⟩ := hV₀ V hV hv ϖ hϖ D (fun v => C.isHomeomorph_twisted v.val (D v))
    μ B hB ho hd
  refine ⟨D,μ,inferInstance,δ,hδ,?_⟩
  intro t ft ha g
  obtain ⟨a,f,hf,_,_⟩ := kpLinearOrbitalWeight e he C.hcoeff V D C.ε.val C.ε.property hr h1 hv μ ft ha
  obtain ⟨g',_,hs⟩ := ht t ft ha a f hf g
  exact ⟨g',kpLinearCompletionTests e he V f,d,t,kpOrbitalWordScale V n a r,hs⟩

/-- The same comparison in lower ranks provides the induction needed
for the simultaneous word expansion. -/
theorem KPGenuineTransferredComparisonStatement.transferred
    (h : KPGenuineTransferredComparisonStatement) : KPTransferredBlockComparisonStatement := by
  intro K _ _ _ n _ hζ r hr c h1 C e he heK ν hν hne hfin
  obtain ⟨V₀,hV₀⟩ := h K n hζ r hr c h1 C e he heK ν hν hne
  refine ⟨V₀, ?_⟩
  intro V hV hv ϖ hϖ σ G D hD μ hμ B hB ho hd m I
  obtain ⟨d,δ,χ,hδ,hχ,ht⟩ := hV₀ V hV hv ϖ hϖ D hD μ B hB ho hd
  refine ⟨d,δ,χ,hδ,hχ,?_⟩
  intro t ft ha a f hf g T
  obtain ⟨g',hg',hs⟩ := ht t ft ha a f hf g
  exact ⟨g', KPGenuineBlockSystem hζ c, hg', (h.comparison hζ c e he heK).induction, hs⟩

theorem kpInvariantSpectralExpansion_of_genuineTransferredComparison
    (h : KPGenuineTransferredComparisonStatement) : KPInvariantSpectralExpansionStatement :=
  kpInvariantSpectralExpansion_of_transferredBlocks h.transferred


end Langlands.KazhdanPatterson
