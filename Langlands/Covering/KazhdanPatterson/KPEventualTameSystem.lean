import Langlands.Covering.KazhdanPatterson.KPPositiveWordSpectrum
import Langlands.Covering.KazhdanPatterson.KPGenuineArchimedeanFactorProof
import Langlands.Covering.KazhdanPatterson.KPBlockWordExpansion

/-! # Detection of isobaric systems after enlarging the exceptional set -/
noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 3200000

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory _root_.MeasureTheory.Measure Langlands.Global NumberField IsDedekindDomain
open KTheory GlobalClassFieldTheory.Reciprocity Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Correspondence Langlands.Unramified Langlands.BaseChange
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r + 1) c)
open Langlands.Automorphic Langlands.TraceFormula Filter
open GeneralLinear.Iwasawa (IsUniformizingElement)

open Langlands.Global.ArchimedeanGL Langlands.TraceFormula.ArchimedeanUnitary
open Langlands.HarmonicAnalysis
open scoped Classical

namespace KPTraceCoverData

local notation "Q" => KPAutomorphicQuotient C.datum C.rationalLift

/-- Every genuine discrete summand has a nonzero vector fixed under all finite
level translations outside any sufficiently large set of finite places. -/
theorem eventually_outsideFixed :
    letI := C.topology
    ∀ {ν : Measure Q} (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
      {X : Submodule ℂ (Lp ℂ 2 ν)}, IsKPDiscreteAutomorphicRepresentation ν hν C.ε.val X →
    ∃ V₀ : Finset (Global.FinitePlace K), ∀ V : Finset (Global.FinitePlace K), V₀ ⊆ V →
      ∃ x ∈ X, x ≠ 0 ∧ ∀ a ∈ kpOutsideLevel C.datum.liftedLevel (Set.range (selected V)),
        kpL2RightAction ν hν (C.traceFiniteMap a) x = x := by
  let := C.topology
  have : ∀ i, IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group
  intro ν hν hfin X hx
  obtain ⟨P, hi, _, S, hS⟩ := kpGenuineArchimedeanFactor K n hζ r c C.hc C.ρ C.J C.hJ C.s C.hs
    C.hcoeff C.hTor C.levels C.proj ν hν hfin C.ε.val C.ε.property X hx
  obtain ⟨x, hxP, hne⟩ := (Submodule.ne_bot_iff _).mp hi.1
  refine ⟨S.toLeft, fun V hV => ⟨x.val, x.property, fun h => hne (Subtype.ext h), ?_⟩⟩
  intro a ha
  apply congrArg (fun y : X => y.val) (hS (C.datum.restrictIn (kpArchimedeanPlaces K)ᶜ a) _ x hxP)
  refine ⟨fun i => ?_, fun i h => ?_⟩
  · by_cases h : i ∈ (kpArchimedeanPlaces K)ᶜ
    · rw [C.datum.restrictIn_apply_of_mem _ h]; exact ha.1 i
    · rw [C.datum.restrictIn_apply_of_notMem _ h]; exact (C.datum.liftedLevel i).one_mem
  · cases i with
    | inl v =>
      rw [C.datum.restrictIn_apply_of_mem _ (by simp [kpArchimedeanPlaces])]
      exact ha.2 _ ⟨⟨v, hV (Finset.mem_toLeft.mpr h)⟩, rfl⟩
    | inr w =>
      exact C.datum.restrictIn_apply_of_notMem _
        (Set.notMem_compl_iff.mpr (inr_mem_kpArchimedeanPlaces w))

end KPTraceCoverData

variable [CompactSpace (AdeleQuotient K)]

/-- Changing the finite exceptional set and keeping almost all Euler factors
preserves an isobaric realization. -/
theorem KPHasIsobaricParameters.of_eventually {U V : Finset (Global.FinitePlace K)}
    {D : IsobaricData K} {p : {v // v ∉ U} → Eigenvalues (r+1)}
    {u : {v // v ∉ V} → Eigenvalues (r+1)} (h : KPHasIsobaricParameters (V := V) D u)
    (he : ∀ᶠ v in cofinite, ∀ (hu : v ∉ U) (hv : v ∉ V),
      (p ⟨v, hu⟩).eulerPolynomial = (u ⟨v, hv⟩).eulerPolynomial) :
    KPHasIsobaricParameters (V := U) D p := by
  obtain ⟨s, hs, ht⟩ := h
  refine ⟨s, hs, ?_⟩
  filter_upwards [he, ht, V.eventually_cofinite_notMem] with v hv ht hV hU h₀
  exact (hv hU hV).trans (ht hV h₀)

open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme
open Langlands.Global.AdelicGroupPoints Langlands.Global.RestrictionSplitCentre
open Langlands.Automorphic.DiscreteHeckeIsolation GeneralLinearLocalChart
open NormalizedTwoCocycle.Extension (inl)
open Langlands.HarmonicAnalysis.Distribution (IsAntiGenuine)
private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)
private local instance (p : Global.FinitePlace K) : TotallyDisconnectedSpace (PlaceGroupPoints K
    (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)) (.inr p)) :=
  GeneralLinearLocalChart.totallyDisconnectedSpace K r p

open Langlands.BaseChange KPSphericalCuspidalFamily NumberField IsDedekindDomain
attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
private local instance : MeasurableSpace (InfiniteAdelicGL K (r + 1)) :=
  ArchimedeanGL.borelMeasurableSpace K (r + 1)
private local instance : BorelSpace (InfiniteAdelicGL K (r + 1)) :=
  ArchimedeanGL.borelMeasurableSpace_borelSpace K (r + 1)

namespace KPTraceCoverData

local notation "Q" => KPAutomorphicQuotient C.datum C.rationalLift
variable (hr : 0 < r) (h1 : KPMezoAssumptionOne n (r+1) c)
  (R : ∀ (s : ℕ) (U : Finset (Global.FinitePlace K)), ({v // v ∉ U} → Eigenvalues (s+1)) → Prop)

/-- At a single finite set the test comparison may use any linear test, scale
and label for each anti-genuine test, with signed corrections from `R`. -/
def HasTameBlockComparison (V : Finset (Global.FinitePlace K))
    (hv : ∀ w : {v // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈
      kpNumberFieldTamePlaces (K := K) n)
    (ϖ : ∀ w : {v // v ∉ V}, (HeightOneSpectrum.adicAbv K w.val).Completionˣ) :
    letI := C.topology
    ∀ {ν : Measure Q} (_hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν],
      Set (Submodule ℂ (Lp ℂ 2 ν)) → Prop := by
  let := C.topology
  let := C.group
  let := C.datum.adelicTopology
  intro ν hν hfin B
  let σ := fun v : V => kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ
  let G := fun v : V => (σ v).Extension
  exact ∃ D : ∀ v, LocalSplitData (projection (σ v)),
    letI : ∀ v, TopologicalSpace (G v) := fun v => (D v).topology
    letI : ∀ v, MeasurableSpace (G v) := fun _ => borel _
    ∃ (μ : ∀ v, Measure (G v)) (_hμ : ∀ v, (μ v).IsHaarMeasure) (δ : Submodule ℂ (Lp ℂ 2 ν) → ℝ),
    C.TraceCentralLabels ν hν B δ ∧ ∀ (t : ℝ) (ft : ∀ v, SchwartzBruhat (G v)),
      (∀ v, IsAntiGenuine (inl (σ v))
        (kpFinitePlaceCoefficientCharacter hζ v.val C.ε.val C.ε.property).val (ft v)) →
      ∀ g : SmoothCompactKernel K (r+1),
      let T := C.traceTest hr h1 V D (leftHaarMeasure K (r+1)) ν hν B δ t μ ft g
      ∃ (g' : SmoothCompactKernel K (r+1))
        (f : ∀ v : Global.FinitePlace K, SchwartzBruhat (PlaceGroupPoints K
          (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)) (.inr v)))
        (d : KPLinearIndex K r → ℝ) (t' : ℝ) (a : ℂ),
        KPBlockWordExpansion R V r (fun l => a * kpLinearRestrictedWordTrace V g' f d t' l -
          operatorTrace (C.tameWordOperator V hv ϖ hν l ∘L T))

end KPTraceCoverData

variable (R : ∀ (s : ℕ) (U : Finset (Global.FinitePlace K)), ({v // v ∉ U} → Eigenvalues (s+1)) → Prop)

/-- Realization by a genuine summand with a block comparison at arbitrarily
large finite sets. Only eventual agreement of the Euler factors is needed. -/
def KPComparedTameSystem (r : ℕ) (U : Finset (Global.FinitePlace K))
    (p : {v // v ∉ U} → Eigenvalues (r+1)) : Prop :=
  ∃ (n : ℕ) (_hn : NeZero n) (hζ : (primitiveRoots n K).Nonempty) (c : ℤ)
    (hr : 0 < r) (h1 : KPMezoAssumptionOne n (r+1) c) (C : KPTraceCoverData hζ (r+1) c),
  letI := C.topology
  ∃ (ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift))
    (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) (_hfin : IsFiniteMeasure ν)
    (B : Set (Submodule ℂ (Lp ℂ 2 ν))) (X : Submodule ℂ (Lp ℂ 2 ν)),
    ν ≠ 0 ∧ (∀ Y ∈ B, IsIrreducibleSubrepresentation (kpL2RightAction ν hν) Y) ∧
    B.Pairwise (fun Y Z => Y ⟂ Z) ∧ (sSup B).topologicalClosure = discretePart (kpL2RightAction ν hν) ∧
    X ∈ B ∧ IsKPDiscreteAutomorphicRepresentation ν hν C.ε.val X ∧
    ∀ V₀ : Finset (Global.FinitePlace K), ∃ (V : Finset (Global.FinitePlace K))
      (hv : ∀ w : {v // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈
        kpNumberFieldTamePlaces (K := K) n)
      (ϖ : ∀ w : {v // v ∉ V}, (HeightOneSpectrum.adicAbv K w.val).Completionˣ),
      V₀ ⊆ V ∧ C.HasTameBlockComparison hr h1 R V hv ϖ hν B ∧
      ∀ᶠ v in cofinite, ∀ (hu : v ∉ U) (hw : v ∉ V),
        (p ⟨v, hu⟩).eulerPolynomial = (C.tameSystem V hv ϖ hν X ⟨v, hw⟩).eulerPolynomial

variable {R} {U : Finset (Global.FinitePlace K)} {p : {v // v ∉ U} → Eigenvalues (r+1)}

theorem KPComparedTameSystem.isobaric (h : KPComparedTameSystem R r U p)
    (ih : ∀ s < r, ∀ V z, R s V z → ∃ D, KPHasIsobaricParameters (V := V) D z) :
    ∃ D, KPHasIsobaricParameters (V := U) D p := by
  obtain ⟨n, hn, hζ, c, hr, h1, C, ν, hν, hfin, B, X, hne, hB, ho, hd, hX, hdis, h⟩ := h
  let := C.topology
  let := C.group
  let := C.datum.adelicTopology
  obtain ⟨V₀, hV₀⟩ := C.eventually_outsideFixed hν hdis
  obtain ⟨V, hv, ϖ, hV, ⟨D, μ, hμ, δ, hδ, ht⟩, he⟩ := h V₀
  let G := fun v : V => (kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ).Extension
  let : ∀ v, TopologicalSpace (G v) := fun v => (D v).topology
  let : ∀ v, MeasurableSpace (G v) := fun _ => borel _
  obtain ⟨ft,g,ha,hx,hnn,hb,hs⟩ := C.exists_positiveTameExpansion V hv ϖ hr h1 D
    (leftHaarMeasure K (r+1)) ν hν B δ μ hne hB ho hd hδ X hX hdis (hV₀ V hV)
  obtain ⟨g',f,d,t,a,hc⟩ := ht (δ X) ft ha g
  obtain ⟨A,hA⟩ := kpDetectIsobaricParameter
    (kpIsobaricWordExpansion_of_proper V g' f d t a (hc.of_lower ih))
    (kpDiscreteTraceWeight B (C.traceTest hr h1 V D (leftHaarMeasure K (r+1)) ν hν B δ (δ X) μ ft g))
    (C.tameSystem V hv ϖ hν) hb hs X hx (fun Y _ => hnn Y)
  exact ⟨A, hA.of_eventually he⟩

/-- It suffices to compare genuine summands after enlarging their exceptional
sets, provided the remaining cases (in particular rank one) are isobaric. -/
theorem kpBlockTraceInduction_of_tame (h : ∀ r U p, R r U p →
    (∃ D, KPHasIsobaricParameters (V := U) D p) ∨ KPComparedTameSystem R r U p) :
    KPBlockTraceInduction R := by
  suffices hi : ∀ r U p, R r U p → ∃ D, KPHasIsobaricParameters (V := U) D p from
    fun r U p hp => Or.inl (hi r U p hp)
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro U p hp
    exact (h r U p hp).elim id (fun hc => hc.isobaric ih)

end Langlands.KazhdanPatterson
