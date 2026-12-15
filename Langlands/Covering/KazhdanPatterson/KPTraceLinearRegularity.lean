import Langlands.Covering.KazhdanPatterson.KPTraceLinearSmooth
import Langlands.Covering.KazhdanPatterson.KPTraceAdelicTensor

/-! # Linear word traces from local tensor hypotheses -/
noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Global Automorphic CompletionPadic Langlands.Unramified
open Langlands.BaseChange Langlands.Correspondence Langlands.TraceFormula


variable {K : Type} [Field K] [NumberField K]
  {r : ℕ} {V : Finset (Global.FinitePlace K)}
local notation "W" => {v // v ∉ V}
open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Analysis Langlands.Analysis.OperatorIdeals
open GroupSchemeFunctions DiscreteHeckeIsolation
open scoped _root_.CategoryTheory.MonObj

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)
local notation "hGL" => isConnectedReductive_generalLinear K (Fin (r + 1))
open KPSphericalCuspidalFamily Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option quotPrecheck false
local notation "Letter" => W × Fin (r + 2) × Bool
local notation "H" => Lp ℂ 2 (canonicalMeasure K GLG)
open Filter _root_.MeasureTheory.Measure kpTraceCentreCoordinates GeneralLinearGroupPoints
open scoped NNReal
local notation "N" => AdelicGL.determinantNormOne K (r+1)
local notation "A" => AdelicGL K (r+1)
local notation "e" => adelicHomeomorph K (r+1)
local notation "d" => ContinuousMulEquiv.symm (kpTraceNormSplit (K := K) (Nat.succ_ne_zero r))
local notation "L" => fun w => GeneralLinear (r+1) (KTheory.placeCompletion K w)
variable (n : ℕ) [NeZero n]
local notation "J" => adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
  (kpNumberFieldTamePlaces (K := K) n) (r+1)
local notation "Q" => kpNumberFieldAdelicLinearHomeomorph (K := K) n (r+1)
local notation "R" => kpTraceLinearAction K r
private local instance splitMeasurable : MeasurableSpace ℝ≥0ˣ := borel _
private local instance : BorelSpace ℝ≥0ˣ := ⟨rfl⟩
open JacquetLanglands
local notation "Δ" => adelicDeterminantNormOneRational K (r+1)
local notation "δ" => Measure.map (normOneAdelicHomeomorph K (r+1))
  (Measure.haar : Measure (normOneSubgroup K GLG))
open NumberField IsDedekindDomain
open GlobalClassFieldTheory.Reciprocity Langlands.ClassFieldTheory.Global.Artin
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

/-- Supercuspidality in the finite completion coordinates. -/
def kpTraceLinearAt (u : ∀ w, (L) w → ℂ) (v : Global.FinitePlace K) : Prop :=
  let f : GeneralLinear (r+1) (HeightOneSpectrum.adicAbv K v).Completion → ℂ := by exact u (.inl v)
  kpTraceLinearSupercusp (F := (HeightOneSpectrum.adicAbv K v).Completion) f

/-- Extra local hypotheses for the linear factors of an adelic tensor pair. -/
def kpTraceLinearRegularity (u : ∀ w, (L) w → ℂ) : Prop :=
  kpTraceLinearArchSmooth u ∧ (∀ v : Global.FinitePlace K, IsLocallyConstant (u (.inl v))) ∧
  ∃ v : Global.FinitePlace K, kpTraceLinearAt u v

variable [T2Space (AdelicGL K (r+1))] [∀ w, T2Space (GeneralLinear (r+1) (KTheory.placeCompletion K w))]

theorem kpTrace_linearTensor_test {u : ∀ w, (L) w → ℂ}
    (hc : ∀ w, Continuous (u w)) (hk : ∀ w, HasCompactSupport (u w))
    (hu : ∀ᶠ w in cofinite, ∀ g, u w g = if g ∈ (J) w then 1 else 0) :
    Continuous (linearTensor Q u) ∧ HasCompactSupport (linearTensor Q u) := by
  have hprod : kpTraceProjectedProduct (Q).toMonoidHom (fun i => ((J) i : Set ((L) i)))
      (fun i => (id : (L) i → (L) i)) u (linearTensor Q u) := by
    refine ⟨hc,hk,?_,?_,linearTensor_apply Q u⟩
    · exact hu.mono fun i hi g hg => (hi g).trans (ite_eq_left hg)
    · exact hu.mono fun i hi g hg => by
        by_contra hn
        exact hg ((hi g).trans (ite_eq_right hn))
  refine hprod.global (Q).toHomeomorph.isQuotientMap (Q).symm.toHomeomorph.isProperMap
    (fun _ => continuous_id) ?_ ((kpTrace_compact_open_levels (K := K) n (r+1)).mono fun _ hi => hi.1)
  intro x i
  change (Q).symm ((Q) x) i = x i
  rw [ContinuousMulEquiv.symm_apply_apply]

variable [CompactSpace (AdeleQuotient K)]

theorem kpTraceLinearRegularity.word [SecondCountableTopology A] [LocallyCompactSpace N]
    [MeasurableSpace N] [BorelSpace N] [DiscreteTopology Δ]
    (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure] [SigmaFinite α] (c : ℂ)
    (ρ : Measure (Subgroup.center N)) [SigmaFinite ρ] [IsFiniteMeasureOnCompacts ρ]
    {ψ : Subgroup.center N →* ℂˣ} {a : Subgroup.center N → ℂ} {Λ : Subgroup (Subgroup.center N)}
    (hψ : Continuous ψ) (ha : kpTraceCutoff Λ a)
    {u : ∀ w, (L) w → ℂ} (hc : ∀ w, Continuous (u w)) (hk : ∀ w, HasCompactSupport (u w))
    (hu : ∀ᶠ w in cofinite, ∀ g, u w g = if g ∈ (J) w then 1 else 0)
    (h : kpTraceLinearRegularity u) :
    letI : SecondCountableTopology N := Topology.IsEmbedding.subtypeVal.secondCountableTopology
    letI : T2Space N := Topology.IsEmbedding.subtypeVal.t2Space
    letI := (kpTraceLinearUnitary.haar (K := K) (r := r)).1
    letI := (kpTraceLinearUnitary.haar (K := K) (r := r)).2
    ∃ T, kpTraceLinearOperator (kpTraceSplitCut d α c ρ ψ a (linearTensor Q u)) T ∧
      ∀ (l : List Letter) (s : ℝ),
      kpTraceOperatorTrace Δ δ (kpTraceSplitCut d α c ρ ψ a (linearTensor Q (kpTraceLinearInsert l u)))
        (kpTraceLinearWordTrace T (fun _ => s) s l) := by
  have : SecondCountableTopology N := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : T2Space N := Topology.IsEmbedding.subtypeVal.t2Space
  obtain ⟨hδ,hδ'⟩ := kpTraceLinearUnitary.haar (K := K) (r := r)
  obtain ⟨ha',hl,v,hs⟩ := h
  have h1 : ∀ᶠ w in cofinite, ∀ k ∈ (J) w, u w k = 1 :=
    hu.mono fun w h k h' => (h k).trans (ite_eq_left h')
  obtain ⟨hC,hK⟩ := kpTrace_linearTensor_test n hc hk hu
  have ht := ha'.test n hk hl hu hC hK
  have hv := kpTraceLinearSupercusp.slices n v h1 hs (hc _) (hk _)
  obtain ⟨T,hT⟩ := kpTraceLinearSlices.cutOperator α c ρ hψ ha hv ht
  exact ⟨T,hT,kpTraceLinearInsert.trace (V := V) n α c ρ hψ ha h1 hC hK hT⟩

end Langlands.KazhdanPatterson
