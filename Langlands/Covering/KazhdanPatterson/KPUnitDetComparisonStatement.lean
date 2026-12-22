import Langlands.Covering.KazhdanPatterson.KPUnitDetCharacter
import Langlands.Covering.KazhdanPatterson.KPLinearSplitAverageTest
import Langlands.Covering.KazhdanPatterson.KPMixedTransferredComparisonStatement

/-! # Trace comparison on the kernel of the archimedean determinant norm -/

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

/-- Mixed comparison with test functions on the determinant-norm-one group
and irreducible unitary representations of this same group. -/
def KPUnitDetComparisonStatement : Prop :=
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
    (P : I → KPUnitDetRep K (r+1)),
    C.TraceCentralLabels ν hν B δ ∧ ∀ t : ℝ,
    ∀ ft : ∀ p, SchwartzBruhat (G p), (∀ p, IsAntiGenuine (inl (σ p))
      (kpFinitePlaceCoefficientCharacter hζ p.val C.ε.val C.ε.property).val (ft p)) →
    ∀ (a : V → ℝ≥0) (f : ∀ p : V, SchwartzBruhat (M p.val)),
    (∀ p, (μ p).map (projection (σ p)) = a p • kpLinearCompletionHaar e he r p.val ∧
      KPLinearOrbitalMatch (D p) (f p) (ft p)) →
    ∀ g : KPUnitDetTest K (Nat.succ_pos r),
    let T := C.traceTest hr h1 V D m ν hν B δ t μ ft g.lift
    ∃ g' : KPUnitDetTest K (Nat.succ_pos r),
      (∀ i : I, d i.linearIndex = t → operatorTrace (kpLinearInfiniteOperator i.linearIndex g'.lift) =
        (P i).character (Nat.succ_pos r) m g) ∧
      KPMixedBlockIdentity hζ c V r (kpOrbitalWordScale V n a r)
        (kpLinearRestrictedWordTrace V g'.lift (kpLinearCompletionTests e he V f) d t)
        (fun l => operatorTrace (C.tameWordOperator V hv ϖ hν l ∘L T))

/-- Lift the witnesses and extend the representations trivially along the
positive real scalar factor. -/
theorem KPUnitDetComparisonStatement.mixed
    (h : KPUnitDetComparisonStatement) : KPMixedTransferredComparisonStatement := by
  intro K _ _ _ n _ hζ r hr c h1 C e he heK ν hν hne hfin
  obtain ⟨V₀,hV₀⟩ := h K n hζ r hr c h1 C e he heK ν hν hne
  refine ⟨V₀, ?_⟩
  intro V hV hv ϖ hϖ σ G D hD μ hμ B hB ho hd m I
  obtain ⟨d,δ,P,hδ,ht⟩ := hV₀ V hV hv ϖ hϖ D hD μ B hB ho hd
  let hr' := Nat.succ_pos r
  refine ⟨d,δ,fun i k => (P i).character hr' m (KPUnitDetTest.ofKernel hr' k),hδ,?_,?_⟩
  · intro i
    exact ⟨(P i).H, inferInstance, inferInstance, inferInstance, (P i).extend hr',
      fun k => (P i).test hr' m (KPUnitDetTest.ofKernel hr' k),
      (P i).extend_irreducible hr', (P i).isIntegrated_ofKernel hr' m, fun _ => rfl⟩
  intro t ft ha a f hf k T
  obtain ⟨g',hg',hs⟩ := ht t ft ha a f hf (KPUnitDetTest.ofKernel hr' k)
  refine ⟨g'.lift,hg',?_⟩
  have heq := C.traceTest_eq_of_splitAverage_eq hr h1 V D m ν hν B δ t μ ft
    (KPUnitDetTest.lift_ofKernel hr' k)
  rw [heq] at hs
  exact hs

theorem kpInvariantSpectralExpansion_of_unitDetComparison
    (h : KPUnitDetComparisonStatement) : KPInvariantSpectralExpansionStatement :=
  kpInvariantSpectralExpansion_of_mixedTransferredComparison h.mixed

end Langlands.KazhdanPatterson
