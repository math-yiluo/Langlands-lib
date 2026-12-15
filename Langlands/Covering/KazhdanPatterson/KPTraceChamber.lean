import Langlands.Covering.CentralCoverNormOneRemainder
import Langlands.Covering.KazhdanPatterson.KPTraceSmoothImage

/-! # Maximal constant terms on the KP quotient -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson.KPTraceCoverData

open _root_.MeasureTheory Langlands.Global NumberField IsDedekindDomain KTheory
open Langlands.Covering.CentralCover Langlands.Global.ArchimedeanGL
open Langlands.Automorphic.GroupSchemeFunctions Langlands.GroupScheme
open Langlands.QuotientIntegration Langlands.Analysis Langlands.TraceFormula
open GlobalClassFieldTheory.Reciprocity Filter _root_.Topology
open NormalizedTwoCocycle.Extension (projection)
open AdelicGroupPoints InfiniteAdelicGroupPoints RepresentationGrowth
open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped NNReal Classical CategoryTheory.MonObj
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)

local notation "E" => C.datum.cocycle.Extension
local notation "π" => kpCoverProjection C.datum
local notation "S" => kpLinearScheme K (r+1)
local notation "Δ" => kpAutomorphicSubgroup C.datum C.rationalLift
local notation "q" => LeftCosetSpace.mk Δ
local notation "Q" => KPAutomorphicQuotient C.datum C.rationalLift
local notation "hs" => (isConnectedReductive_generalLinear K (Fin (r+1))).smoothDimension_spec
local notation "hc" => adelicDifferentialCommutator_of_smooth K S hs
local notation "ρ" => (𝟙 S : MatrixRepresentation S (Fin (r+1)))

private local instance : LocallyOfFiniteType (S).X.hom :=
  have := (isConnectedReductive_generalLinear K (Fin (r+1))).smooth
  inferInstance

local notation "σ" => kpCoverRationalLift C.datum C.rationalLift
open AdelicSubgroupPoints AdelicSiegelFactors

/-- Representatives and optional maximizing roots chosen once for the quotient. -/
structure TraceChamber where
  P : StandardParabolicFamily K S
  lifts : letI := C.topology
          letI := C.datum.adelicTopology
          CoverStandardRadicalLifts P π σ
  rep : Q → E
  root : Q → Option P.top.val
  section_eq : ∀ x, q (rep x) = x
  rapid : letI := C.topology
          letI := C.group
          letI := C.datum.adelicTopology
          letI := C.datum.adelic_isTopologicalGroup C.levels
          ∃ T, IsRapidRemainderSet hs hc ρ P lifts T ∧ ∀ x, (rep x, root x) ∈ T

theorem nonempty_traceChamber : Nonempty C.TraceChamber := by
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  let := C.datum.adelic_isTopologicalGroup C.levels
  let cov := isFiniteCentralCovering_kpCoverProjection C.datum C.levels C.proj
  have hσ := WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ C.s C.hs
    C.hcoeff C.hTor
  have hA : ∀ a : rootsOfUnity n K, a ^ n = 1 := fun a => Subtype.ext a.property
  obtain ⟨P, lifts, T, hT⟩ := exists_rapidRemainderSet hs hc ρ cov
    (isRationalLift_kpCoverRationalLift C.datum C.rationalLift hσ)
    (isConnectedReductive_generalLinear K (Fin (r+1))) (Nat.succ_pos r)
  have hh (u : Q) : ∃ y : E, ∃ s, q y = u ∧ (y,s) ∈ T := by
    obtain ⟨y, hy, rfl⟩ := kpTrace_normOne_surjective C.datum C.levels C.proj C.rationalLift
      (Nat.succ_ne_zero r) hA u
    obtain ⟨a,s,ha⟩ := hT.2.1 y hy
    have ham : σ a ∈ C.rationalLift.range := by
      rw [← range_kpCoverRationalLift C.datum C.rationalLift]
      exact ⟨a,rfl⟩
    exact ⟨_, s, LeftCosetSpace.mk_subgroup_mul Δ
      ⟨_, (le_sup_right : C.rationalLift.range ≤ Δ) ham⟩ y, ha⟩
  choose rep root hrep hroot using hh
  exact ⟨P,lifts,rep,root,hrep,T,hT,hroot⟩

variable {C}

/-- Evaluate the selected maximal constant term, using zero if no root was selected. -/
def TraceChamber.mainTerm (A : C.TraceChamber) (f : Q → ℂ) (x : Q) : ℂ :=
  letI := C.topology
  letI := C.datum.adelicTopology
  (A.root x).elim 0 (fun α => A.lifts.constantTerm (A.P.omitSimpleRoot α.val) (f ∘ q) (A.rep x))

theorem TraceChamber.mainTerm_cuspidal (A : C.TraceChamber) (f : Q → ℂ)
    (hf : letI := C.topology
          letI := C.datum.adelicTopology
          A.lifts.IsCuspidalAlong A.P.top (f ∘ q)) : A.mainTerm f = 0 := by
  let := C.topology
  let := C.datum.adelicTopology
  funext x
  unfold mainTerm
  cases A.root x with
  | none => rfl
  | some α =>
    have hlt : A.P.omitSimpleRoot α.val < A.P.top :=
      ⟨Set.sdiff_subset, fun h => (h α.property).2 rfl⟩
    simp only [Option.elim_some, hf _ hlt, Pi.zero_apply]

theorem TraceChamber.bounded_sub_mainTerm (A : C.TraceChamber) :
    letI := C.topology
    letI := C.group
    letI := C.datum.adelicTopology
    ∀ {N : ℕ} {f : Q → ℂ}, C.TraceSmooth N f →
      ∃ b : ℝ, 0 ≤ b ∧ ∀ x, ‖f x - A.mainTerm f x‖ ≤ b := by
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  let := C.datum.adelic_isTopologicalGroup C.levels
  intro N f hf
  obtain ⟨_,hsm,hg⟩ := hf
  obtain ⟨T,hT,hr⟩ := A.rapid
  have hi : IsLeftInvariantUnder (σ).range (f ∘ q) := by
    rw [range_kpCoverRationalLift C.datum C.rationalLift]
    intro y hy x
    exact congrArg f (LeftCosetSpace.mk_subgroup_mul Δ
      ⟨y, (le_sup_right : C.rationalLift.range ≤ Δ) hy⟩ x)
  obtain ⟨b,hb,hbound⟩ := hT.2.2 _ hsm hi N (Nat.cast_nonneg _) (fun D => by
    simpa only [Real.rpow_natCast] using hg D) 0
  refine ⟨b,hb,fun x => ?_⟩
  have h := hbound _ _ (hr x)
  rw [pow_zero, mul_one] at h
  unfold mainTerm
  cases he : A.root x <;>
    simpa only [he, CoverStandardRadicalLifts.chamberRemainder, Option.elim_some, Option.elim_none,
      CoverStandardRadicalLifts.constantTermRemainder, Pi.sub_apply, Function.comp_apply, A.section_eq,
      sub_zero] using h

variable (hr : 0 < r) (h1 : KPMezoAssumptionOne n (r+1) c)
  (V : Finset (HeightOneSpectrum (𝓞 K)))
variable (D : ∀ v : V, LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ)))
variable [MeasurableSpace (InfiniteAdelicGL K (r+1))] [BorelSpace (InfiniteAdelicGL K (r+1))]
  (m : Measure (InfiniteAdelicGL K (r+1))) [m.IsHaarMeasure]

/-- For a fixed label it suffices to majorize only the selected constant terms. -/
theorem TraceChamber.smoothing_of_mainTerm (A : C.TraceChamber) (hv : ∀ w : {v // v ∉ V},
    (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n) :
    letI := C.topology
    letI := C.group
    letI := C.datum.adelicTopology
    ∀ (ν : Measure Q) (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
      (B : Set (Submodule ℂ (Lp ℂ 2 ν))) (d : Submodule ℂ (Lp ℂ 2 ν) → ℝ) (t : ℝ), ν ≠ 0 →
      (∀ N : ℕ, ∃ g : ℕ → Q → ℝ, (∀ i, (∀ x, 1 ≤ ‖g i x‖) ∧ Continuous (g i) ∧ Integrable (fun x => g i x ^ 2) ν) ∧
        ∀ z ∈ kpLabelSpace hν C.ε.val B d t, ∀ f : Q → ℂ, C.TraceSmooth N f →
          (z : Q → ℂ) =ᵐ[ν] f → ∃ (i : ℕ) (b : ℝ), ∀ x, ‖A.mainTerm f x‖ ≤ b * ‖g i x‖) →
      C.traceLevelSmoothing hr h1 V D m ν hν B d t := by
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  intro ν hν hfin B d t hne hb
  apply C.traceLevelSmoothing_of_growth hr h1 V D m ν hν B d t hne
  apply C.traceLevelGrowth_of_smoothBounds hr h1 V D m hv ν hν B d t hne
  intro N
  obtain ⟨g,hg,hmain⟩ := hb N
  refine ⟨g,fun i => (hg i).2,fun z hz f hf he => ?_⟩
  obtain ⟨i,b,hb'⟩ := hmain z hz f hf he
  obtain ⟨c,hc',hd⟩ := A.bounded_sub_mainTerm hf
  refine ⟨i,c+b,fun x => ?_⟩
  rw [add_mul]
  exact (norm_le_norm_sub_add (f x) (A.mainTerm f x)).trans
    (add_le_add ((hd x).trans (le_mul_of_one_le_right hc' ((hg i).1 x))) (hb' x))

/-- Cuspidality of smooth representatives in a label suffices for smoothing. -/
theorem TraceChamber.smoothing_of_cuspidal (A : C.TraceChamber) (hv : ∀ w : {v // v ∉ V},
    (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n) :
    letI := C.topology
    letI := C.group
    letI := C.datum.adelicTopology
    ∀ (ν : Measure Q) (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
      (B : Set (Submodule ℂ (Lp ℂ 2 ν))) (d : Submodule ℂ (Lp ℂ 2 ν) → ℝ) (t : ℝ), ν ≠ 0 →
      (∀ N : ℕ, ∀ z ∈ kpLabelSpace hν C.ε.val B d t, ∀ f : Q → ℂ, C.TraceSmooth N f →
        (z : Q → ℂ) =ᵐ[ν] f → A.lifts.IsCuspidalAlong A.P.top (f ∘ q)) →
      C.traceLevelSmoothing hr h1 V D m ν hν B d t := by
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  intro ν hν hfin B d t hne hb
  apply A.smoothing_of_mainTerm hr h1 V D m hv ν hν B d t hne
  intro N
  refine ⟨fun _ _ => 1, fun _ => ⟨fun _ => by simp, continuous_const, integrable_const _⟩,
    fun z hz f hf he => ⟨0, 0, fun x => ?_⟩⟩
  simp [A.mainTerm_cuspidal f (hb N z hz f hf he)]

end Langlands.KazhdanPatterson.KPTraceCoverData
