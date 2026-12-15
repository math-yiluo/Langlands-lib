import Langlands.Covering.KazhdanPatterson.KPTraceLinearUnitary
import Langlands.Covering.KazhdanPatterson.KPTraceLinearWordIntegral
import Langlands.TraceFormula.GroupSchemeTwistedCuspidalSpectralExpansionProof
import Langlands.Analysis.TraceClassIdealProof

/-! # Linear trace of an inserted tensor with cuspidal image -/
noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Global Automorphic CompletionPadic Langlands.Unramified
open Langlands.BaseChange Langlands.Correspondence Langlands.TraceFormula

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
  kpGlobalLiftRationalGroup kpGlobalLiftContinuousGroup kpGlobalLiftSmoothGroup
  kpGlobalLiftFormsGroup kpGlobalLiftStableGroup kpGlobalLiftOperatorGroup

variable {K : Type} [Field K] [NumberField K]
  {r : ℕ} {V : Finset (FinitePlace K)}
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
attribute [local instance] CuspidalSpectralPresentation.associatedSpectrumLocalTopology
  CuspidalSpectralPresentation.associatedSpectrumLocalTopologicalGroup
  CuspidalSpectralPresentation.associatedSpectrumLocalMeasurableSpace
  CuspidalSpectralPresentation.associatedSpectrumLocalBorelSpace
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
local notation "Cusp" => canonicalFullAEL2CuspidalSubmodule K GLG centralSplitTorusCharacter
  parabolicDynamic hGL
private local instance : CompleteSpace Cusp :=
  (isClosed_canonicalFullAEL2CuspidalSubmodule K GLG centralSplitTorusCharacter
    parabolicDynamic hGL).completeSpace_coe
open JacquetLanglands
local notation "Δ" => adelicDeterminantNormOneRational K (r+1)
local notation "δ" => Measure.map (normOneAdelicHomeomorph K (r+1))
  (Measure.haar : Measure (normOneSubgroup K GLG))

/-- Trace class integrated action on the canonical space with cuspidal image. -/
def kpTraceLinearOperator [MeasurableSpace N] (k : N → ℂ) (T : H →L[ℂ] H) : Prop :=
  (∀ x, T x = ∫ g, k g • R g x ∂δ) ∧ IsTraceClass T ∧ ∀ x, T x ∈ Cusp

private theorem cuspIntegral {X : Type} [MeasurableSpace X] {m : Measure X} {f : X → H}
    (hf : ∀ x, f x ∈ Cusp) : ∫ x, f x ∂m ∈ Cusp := by
  by_cases h : Integrable f m
  · exact integral_mem_of_forall_mem _ h hf
  · rw [integral_undef h]
    exact (Cusp).zero_mem

theorem kpTraceAmbientWord.cuspidal (l : List Letter) (x : H) (hx : x ∈ Cusp) :
    kpTraceAmbientWord l x ∈ Cusp := by
  induction l with
  | nil => exact hx
  | cons w l ih =>
    simp only [kpTraceAmbientWord,List.map_cons,List.prod_cons,mul_apply_eq_comp,
      kpTraceAmbientLetter.apply]
    apply cuspIntegral
    · intro g
      exact (Cusp).smul_mem _ ((canonicalFullAEL2CuspidalSubrepresentation K GLG
        centralSplitTorusCharacter parabolicDynamic hGL).apply_mem_toSubmodule _ ih)

variable [CompactSpace (AdeleQuotient K)]

theorem kpTraceLinearWordTrace.eq_of_cuspidal (l : List Letter) (T : H →L[ℂ] H)
    (ht : IsTraceClass T) (hc : ∀ x, T x ∈ Cusp) (s : ℝ) :
    kpTraceLinearWordTrace T (fun _ => s) s l = operatorTrace (kpTraceAmbientWord l ∘L T) := by
  let B := kpTraceAmbientWord l ∘L T
  have hB : IsTraceClass B := isTraceClass_postcomp T _ ht
  let P := (Cusp).orthogonalProjectionOnto
  let I := (Cusp).subtypeL
  have he : (I ∘L P) ∘L B = B := by
    ext1 x
    exact Submodule.starProjection_eq_self_iff.mpr (kpTraceAmbientWord.cuspidal l (T x) (hc x))
  obtain ⟨h,_,h'⟩ := operatorTraceCyclicity H Cusp B P I hB
  rw [kpTraceLinearWordTrace.const l T s h]
  refine h'.trans ?_
  have he' := (operatorTraceCyclicity H H B (I ∘L P) (ContinuousLinearMap.id ℂ H) hB).2.2
  rw [ContinuousLinearMap.comp_id,ContinuousLinearMap.id_comp,he] at he'
  exact he'.symm
theorem kpTraceLinearInsert.trace [T2Space A] [SecondCountableTopology A] [LocallyCompactSpace N]
    [MeasurableSpace N] [BorelSpace N] [DiscreteTopology Δ] [(δ).IsHaarMeasure] [(δ).IsMulRightInvariant]
    (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure] [SigmaFinite α] (c : ℂ)
    (ρ : Measure (Subgroup.center N)) [SigmaFinite ρ] [IsFiniteMeasureOnCompacts ρ]
    {ψ : Subgroup.center N →* ℂˣ} {a : Subgroup.center N → ℂ} {Λ : Subgroup (Subgroup.center N)}
    (hψ : Continuous ψ) (ha : kpTraceCutoff Λ a)
    {u : ∀ w, (L) w → ℂ} (hu : ∀ᶠ w in cofinite, ∀ k ∈ (J) w, u w k = 1)
    (hk : Continuous (linearTensor Q u)) (hK : HasCompactSupport (linearTensor Q u))
    {T : H →L[ℂ] H} (hT : kpTraceLinearOperator (kpTraceSplitCut d α c ρ ψ a (linearTensor Q u)) T)
    (l : List Letter) (s : ℝ) :
    letI : SecondCountableTopology N := Topology.IsEmbedding.subtypeVal.secondCountableTopology
    letI : T2Space N := Topology.IsEmbedding.subtypeVal.t2Space
    kpTraceOperatorTrace Δ δ (kpTraceSplitCut d α c ρ ψ a (linearTensor Q (kpTraceLinearInsert l u)))
      (kpTraceLinearWordTrace T (fun _ => s) s l) := by
  have : SecondCountableTopology N := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : T2Space N := Topology.IsEmbedding.subtypeVal.t2Space
  obtain ⟨he,ht,hc⟩ := hT
  rw [kpTraceLinearWordTrace.eq_of_cuspidal l T ht hc s]
  refine kpTraceLinearUnitary.trace (fun x => ?_) (isTraceClass_postcomp T _ ht)
  rw [ContinuousLinearMap.comp_apply,he,kpTraceLinearInsert.integral n α c ρ δ hψ ha hu hk hK l x]

end Langlands.KazhdanPatterson
