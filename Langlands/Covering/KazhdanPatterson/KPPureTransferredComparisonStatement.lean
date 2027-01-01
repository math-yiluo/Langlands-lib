import Langlands.Covering.KazhdanPatterson.KPPureBlockComparison
import Langlands.Covering.KazhdanPatterson.KPCorrelationComparisonStatement

/-! # Reduction to mixed comparisons on products at infinity -/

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

open Langlands.Global.RestrictionSplitCentre Langlands.Correspondence
open Langlands.Automorphic.GroupSchemeFunctions Langlands.BaseChange
set_option hygiene false in
local notation "Fv" => fun p : Global.FinitePlace K => (HeightOneSpectrum.adicAbv K p).Completion

local notation "Test" => SmoothCompactKernel K (r+1)

omit [CompactSpace (AdeleQuotient K)] in
theorem KPRealizedArchTrace.map_add {χ : Test → ℂ} (hχ : KPRealizedArchTrace χ) (g k : Test) :
    χ (g+k) = χ g + χ k := by
  obtain ⟨H,_,_,_,σ,A,hσ,hA,he⟩ := hχ
  let m := leftHaarMeasure K (r+1)
  let L := integratedLinearMap m hσ.1 hA
  have ht (f : Test) : IsTraceClass (L f) := by
    obtain ⟨T,hT,ht⟩ := archimedeanUnitaryTraceClass K (r+1) m H σ hσ f
    have h : L f = T := ContinuousLinearMap.ext fun x => (hA f x).trans (hT x).symm
    rwa [h]
  simp only [← he]
  change operatorTrace (L (g+k)) = operatorTrace (L g) + operatorTrace (L k)
  rw [_root_.map_add L, operatorTrace_add _ _ (ht g) (ht k)]

omit [CompactSpace (AdeleQuotient K)] in
theorem KPNormalizedArchTrace.map_add {φ : Test → ℂ} (hφ : KPNormalizedArchTrace φ) (g k : Test) :
    φ (g+k) = φ g + φ k := by
  obtain ⟨J,_,η,b,hη,_,he⟩ := hφ
  simp only [he, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [(hη i).map_add, mul_add]

omit [CompactSpace (AdeleQuotient K)] in
theorem KPNormalizedArchTrace.map_zero {φ : Test → ℂ} (hφ : KPNormalizedArchTrace φ) : φ 0 = 0 := by
  have h := hφ.map_add 0 0
  rw [zero_add] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

/-- After removing diffuse contributions for each pure test separately, add
ordinary tests to retain both the block identity and a selected trace value. -/
theorem KPGenuineBlockIdentity.of_pure {n : ℕ} [NeZero n]
    {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} {V : Finset (Global.FinitePlace K)} {a : ℂ}
    (L T : Test →ₗ[ℂ] (List ({v // v ∉ V} × Fin (r+2) × Bool) → ℂ))
    {ψ φ : Test → ℂ} (hψ : KPNormalizedArchTrace ψ) (hφ : KPNormalizedArchTrace φ) {p : Prop}
    (h : ∀ s, KPArchPureKernel s → ∃ k, KPGenuineBlockIdentity hζ c V r a (L k) (T s) ∧
      (p → ψ k = φ s)) (g : Test) (hg : g ∈ kpArchTensorSpace K (r+1)) :
    ∃ k, KPGenuineBlockIdentity hζ c V r a (L k) (T g) ∧ (p → ψ k = φ g) := by
  refine kpArchTensorSpace.add_induction (P := fun u => ∃ k,
    KPGenuineBlockIdentity hζ c V r a (L k) (T u) ∧ (p → ψ k = φ u)) hg h ?_ ?_
  · refine ⟨0,?_,fun _ => hψ.map_zero.trans hφ.map_zero.symm⟩
    simp only [KPGenuineBlockIdentity, map_zero, Pi.zero_apply, mul_zero, sub_zero]
    exact KPBlockWordExpansion.zero
  · rintro u v ⟨x,hx,ex⟩ ⟨y,hy,ey⟩
    refine ⟨x+y,?_,fun hp => by rw [hψ.map_add, hφ.map_add, ex hp, ey hp]⟩
    unfold KPGenuineBlockIdentity at *
    convert hx.add hy using 1
    funext l
    simp only [map_add, Pi.add_apply]
    ring

/-- Mixed comparison for pure kernels at infinity. One ordinary trace may
be prescribed by a normalized linear combination of unitary traces. -/
def KPPureTransferredComparisonStatement : Prop :=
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
      let T := C.traceTest hr h1 V D m ν hν B δ t μ ft s
      KPMixedBlockIdentity hζ c V r (kpOrbitalWordScale V n a r)
        (kpLinearRestrictedWordTrace V k (kpLinearCompletionTests e he V f) d t)
        (fun l => operatorTrace (C.tameWordOperator V hv ϖ hν l ∘L T))
    (∀ s, KPArchPureKernel s → ∃ k, P s k) ∧ ∀ i : I, d i.linearIndex = t →
      ∃ φ, KPNormalizedArchTrace (K := K) (r := r) φ ∧ ∀ s, KPArchPureKernel s → ∃ k, P s k ∧
        operatorTrace (kpLinearInfiniteOperator i.linearIndex k) = φ s

/-- The first comparison clause suffices to control lower-rank blocks. -/
theorem KPPureTransferredComparisonStatement.comparison
    (h : KPPureTransferredComparisonStatement) {n : ℕ} [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (c : ℤ)
    (e : ∀ p : Global.FinitePlace K, FiniteCompletion K p ≃+* (HeightOneSpectrum.adicAbv K p).Completion)
    (he : ∀ p, Continuous (e p) ∧ Continuous (e p).symm)
    (heK : ∀ p (x : K), e p (algebraMap K (FiniteCompletion K p) x) =
      algebraMap K (HeightOneSpectrum.adicAbv K p).Completion x) :
    KPPureBlockComparison hζ c := by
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
  intro t ft ha g hg
  obtain ⟨a,f,hf,_,_⟩ := kpLinearOrbitalWeight e he C.hcoeff V D C.ε.val C.ε.property hr h1 hv μ ft ha
  obtain ⟨k,hk⟩ := (ht t ft ha a f hf).1 g hg
  exact ⟨k,kpLinearCompletionTests e he V f,d,t,kpOrbitalWordScale V n a r,
    hk.discrete (kpLinearRestrictedWordTrace_atomic V k (kpLinearCompletionTests e he V f) d t)
      (C.traceTest_atomic V hv ϖ hr h1 D ν hν B δ t μ ft g hne hB ho hd hδ)⟩

/-- Separate a cuspidal fibre using correlations of finite tensor sums. -/
theorem KPPureTransferredComparisonStatement.separate
    (h : KPPureTransferredComparisonStatement) : KPSeparateCharacterComparisonStatement := by
  intro K _ _ _ n _ hζ r hr c h1 C e he heK ν hν hne hfin
  have hblocks := (h.comparison hζ c e he heK).induction
  obtain ⟨V₁,hV₁⟩ := h K n hζ r hr c h1 C e he heK ν hν hne
  obtain ⟨V₂,hV₂⟩ := exists_kpTameOutside K n r
  refine ⟨V₁ ∪ V₂, ?_⟩
  intro V hV G D hD μ hμ B hB ho hd I X L i ft hft
  obtain ⟨hv,ϖ,hϖ,hgen⟩ := hV₂ V (Finset.Subset.trans Finset.subset_union_right hV)
  obtain ⟨d,δ,hδ,ht⟩ := hV₁ V (Finset.Subset.trans Finset.subset_union_left hV) hv ϖ hϖ D hD μ B hB ho hd
  let m := leftHaarMeasure K (r+1)
  let Y := {x // L i x}
  let := C.topology
  have := C.group
  let : ∀ v, TopologicalSpace (G v) := fun v => (D v).topology
  have : ∀ v, IsTopologicalGroup (G v) := fun v => (D v).isTopologicalGroup
  have : ∀ v, T2Space (G v) := fun v => (D v).t2Space
  have : ∀ v, LocallyCompactSpace (G v) := fun v => (D v).locallyCompactSpace
  have : ∀ v, TotallyDisconnectedSpace (G v) := fun v => by
    let F := (HeightOneSpectrum.adicAbv K v.1).Completion
    have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r + 1)
    exact (D v).totallyDisconnectedSpace
  let : ∀ v, MeasurableSpace (G v) := fun _ => borel _
  have : ∀ v, BorelSpace (G v) := fun _ => ⟨rfl⟩
  choose U addU modU π hπ hi hir using fun (x : Y) (v : V) =>
    kpDiscreteFiniteComponent K n hζ r c C.hc C.ρ C.J C.hJ C.s C.hs C.hcoeff C.hTor
      C.levels C.proj ν hν hfin v.val (D v) (hD v) x.val (hB x.val x.property.1)
  let : ∀ x v, AddCommGroup (U x v) := addU
  let : ∀ x v, Module ℂ (U x v) := modU
  let j := fun v : V => inl (kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ)
  let ε := fun v : V => (kpFinitePlaceCoefficientCharacter hζ v.val C.ε.val C.ε.property).val
  have hg (x : Y) (v : V) := kpFinitePlace_genuine_of_isotypic hζ v.val c C.hc C.ρ C.hJ
    C.s C.hs C.ε.property x.property.2.1 (hi x v) (hir x v)
  let w (f : ∀ v, SchwartzBruhat (G v)) (x : Y) :=
    ∏ v, Character.distribution (μ v) (π x v) (hπ x v) (f v)
  let A (f : ∀ v, SchwartzBruhat (G v)) (b : ℂ) :=
    KPFibreTraceApproximation (fun x : Y => δ x.val) (d i.linearIndex) (w f) b
  obtain ⟨H, _, _, _, ρ, Z, hirr, hint, hw⟩ := C.exists_traceWeightFamily hr h1 V D m e hv he ϖ hϖ hν hB ho
  let χ := fun x : Y => fun g => operatorTrace (Z x.val g)
  have hχ (x : Y) : KPRealizedArchTrace (χ x) :=
    ⟨H x.val, inferInstance, inferInstance, inferInstance, ρ x.val, Z x.val,
      hirr x.val, hint x.val, fun _ => rfl⟩
  have htest (f : ∀ v, SchwartzBruhat (G v)) (ha : ∀ v, IsAntiGenuine (j v) (ε v) (f v)) :
      (∃ b, A f b) ∧
      ∀
        (W : V → Type) [∀ v, AddCommGroup (W v)] [∀ v, Module ℂ (W v)]
        (τ : ∀ v : V, Representation ℂ
          (GeneralLinear (r + 1) (HeightOneSpectrum.adicAbv K v.1).Completion) (W v))
        (Wt : V → Type) [∀ v, AddCommGroup (Wt v)] [∀ v, Module ℂ (Wt v)]
        (τt : ∀ v, Representation ℂ (G v) (Wt v)),
        (∀ v : V, IsCuspidalRealizationLocalComponent i.val.1 v.1
            (MonoidHom.comp (τ v) (Matrix.GeneralLinearGroup.map (e v.1).toRingHom)) ∧
          IsKPCharacterLift (kpFinitePlace_natCast_ne_zero v.1)
            (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v.1 0 C.hc C.ρ)
            (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v.1) c (D v)
            (kpFinitePlaceCoefficientCharacter hζ v.1 C.ε.val C.ε.property) (τt v) (τ v)) →
        ∀ ht : ∀ v, IsAdmissible (τt v),
          A f (∏ v, Character.distribution (μ v) (τt v) (ht v) (f v)) := by
    obtain ⟨a,F,hF,_,hwF⟩ := kpLinearOrbitalWeight e he C.hcoeff V D C.ε.val C.ε.property hr h1 hv μ f ha
    let f' := kpLinearCompletionTests e he V
      (fun p => kpMatchedTraceScale (Fv p.val) (r+1) n c (a p) • F p)
    have happ (b : ℂ) (hb : ∀ (g' : SmoothCompactKernel K (r+1)) (t : ℝ),
        kpLinearRestrictedWeight V g' f' d t (kpLinearClass i.linearIndex) =
          (if d i.linearIndex = t then b else 0) * operatorTrace (kpLinearInfiniteOperator i.linearIndex g')) :
        A f b := by
      intro t
      let L₀ := kpLinearWordMap V (kpLinearCompletionTests e he V F) d t
      let T₀ := C.traceTestWordMap V hv ϖ hr h1 D ν hν B δ t μ f hne hδ
      let a₀ := kpOrbitalWordScale V n a r
      let ψ := fun k => operatorTrace (kpLinearInfiniteOperator i.linearIndex k)
      have hψ : KPNormalizedArchTrace ψ := kpLinearInfiniteOperator_normalized i.linearIndex
      have hm := ht t f ha a F hF
      extract_lets P at hm
      have hφ : ∃ φ, KPNormalizedArchTrace (K := K) (r := r) φ ∧
          ∀ s, KPArchPureKernel s → ∃ k, P s k ∧ (d i.linearIndex = t → ψ k = φ s) := by
        by_cases hi : d i.linearIndex = t
        · obtain ⟨φ,hφ,hs⟩ := hm.2 i hi
          refine ⟨φ,hφ,fun s hs' => ?_⟩
          obtain ⟨k,hk,heq⟩ := hs s hs'
          exact ⟨k,hk,fun _ => heq⟩
        · refine ⟨ψ,hψ,fun s hs => ?_⟩
          obtain ⟨k,hk⟩ := hm.1 s hs
          exact ⟨k,hk,fun hi' => (hi hi').elim⟩
      obtain ⟨φ,hφ,hk⟩ := hφ
      have hdsc : ∀ s, KPArchPureKernel s → ∃ k,
          KPGenuineBlockIdentity hζ c V r a₀ (L₀ k) (T₀ s) ∧ (d i.linearIndex = t → ψ k = φ s) := by
        intro s hs
        obtain ⟨k,hmk,hval⟩ := hk s hs
        exact ⟨k,hmk.discrete
          (kpLinearRestrictedWordTrace_atomic V k (kpLinearCompletionTests e he V F) d t)
          (C.traceTest_atomic V hv ϖ hr h1 D ν hν B δ t μ f s hne hB ho hd hδ),hval⟩
      refine closure_mono ?_ (hφ.tensor_approximate hχ)
      rintro z ⟨s,hp,hz,heq⟩
      let g := correlation m s.val
      obtain ⟨g',hdisc,hg'⟩ := KPGenuineBlockIdentity.of_pure L₀ T₀ hψ hφ hdsc g
        (kpArchTensorSpace.correlation_mem m s.property)
      obtain ⟨u,hu⟩ := C.traceTest_spectrum V hv ϖ e hr h1 D m he hϖ hgen ν hν B δ t μ f g hB ho hd
        (C.traceLevelSmoothing_of_centralLabels hr h1 V D m hv ν hν B δ hne hδ t)
      obtain ⟨T,q,z',hc⟩ := KPSphericalCuspidalFamily.CoverWordSpectrum.compare_orbital
        V g' e he F d t hr h1 hv a hu (hdisc.proper hblocks)
      obtain ⟨_,_,hmom⟩ := hc.extend (kpOutsideLiftFibre_compatible C.hcoeff he)
      have hsum := hmom.signed.fibre i
      refine ⟨?_,?_⟩
      · intro hn x _
        obtain ⟨k,hk⟩ := hn x
        rw [hk, Complex.mul_re, Complex.natCast_im, zero_mul, sub_zero, Complex.natCast_re]
        exact mul_nonneg (Nat.cast_nonneg k) (hp x)
      · have heq : (if d i.linearIndex = t then b else 0) * z.2 =
            kpLinearRestrictedWeight V g' f' d t (kpLinearClass i.linearIndex) := by
          rw [hb]
          split_ifs with hx
          · rw [show operatorTrace (kpLinearInfiniteOperator i.linearIndex g') = z.2 from
              (hg' hx).trans heq]
          · rw [zero_mul,zero_mul]
        rw [heq]
        refine hsum.congr_fun fun x => ?_
        have hfac := hw i x.val x.property
        have hval : operatorTrace (Z x.val g) = z.1 x := hz x
        let : ∀ v, AddCommGroup (U x v) := addU x
        let : ∀ v, Module ℂ (U x v) := modU x
        refine Eq.trans ?_ (hfac δ t μ f g (U x) (π x) (hπ x) (fun v => ⟨hi x v,hir x v⟩)).symm
        by_cases hx : δ x.val = t
        · simp only [ite_eq_left hx, hval, w]
        · simp only [ite_eq_right hx, zero_mul]
    constructor
    · exact ⟨_,happ _ (fun g' t => kpLinearRestrictedWeight_apply V g' f' d t i.linearIndex
        i.property.2.1 i.property.1)⟩
    · intro W _ _ τ Wt _ _ τt hτ hτt
      exact happ _ (fun g' t => hwF g' d t i W τ Wt τt hτ hτt)
  obtain ⟨u,hu,hint,hs⟩ := KPFibreTraceApproximation.integral_product j ε μ π hπ hg ft
  obtain ⟨b,hb⟩ := (htest u hu).1
  obtain ⟨a,ha⟩ := (htest ft hft).1
  let w' (x : X) := if hx : L i x then w ft ⟨x,hx⟩ else 0
  have heq (x : Y) : w' x.val = w ft x := dite_eq_left x.property
  refine ⟨w', ((ha.hasSum_of_dominated hb hint hs).2.summable.congr (fun x => (heq x).symm)),?_,?_⟩
  · intro x hx W _ _ τ hτ hiτ
    rw [heq ⟨x,hx⟩]
    refine Finset.prod_congr rfl fun v _ => ?_
    obtain ⟨e'⟩ := (hi ⟨x,hx⟩ v).nonempty_equiv (hiτ v).1 (hπ ⟨x,hx⟩ v) (hτ v).1
      (hir ⟨x,hx⟩ v) (hiτ v).2
    rw [Character.distribution_eq_of_equiv (μ v) (hπ ⟨x,hx⟩ v) (hτ v) e']
  · intro W _ _ τ Wt _ _ τt hτ hτt
    have hval := (htest ft hft).2 W τ Wt τt hτ hτt
    exact ((hval.hasSum_of_dominated hb hint hs).2.congr_fun heq).tsum_eq

/-- A comparison restricted to products at infinity gives simultaneous expansions. -/
theorem kpInvariantSpectralExpansion_of_pureTransferredComparison
    (h : KPPureTransferredComparisonStatement) : KPInvariantSpectralExpansionStatement :=
  kpInvariantSpectralExpansion_of_separateCharacterComparison h.separate

end Langlands.KazhdanPatterson
