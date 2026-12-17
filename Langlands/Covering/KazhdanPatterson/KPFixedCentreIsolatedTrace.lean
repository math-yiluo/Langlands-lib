import Langlands.Covering.KazhdanPatterson.KPFixedCentreUnitFixed
import Langlands.Covering.KazhdanPatterson.KPFixedCentreSectorWeights

/-! # Isolating the trace on a prescribed cuspidal source -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson.KPTraceCoverData
open _root_.MeasureTheory Filter Langlands.Global NumberField IsDedekindDomain Langlands.Automorphic
open KTheory GlobalClassFieldTheory.Reciprocity Langlands.Correspondence Langlands.Unramified
open Langlands.BaseChange Langlands.TraceFormula Langlands.Analysis Langlands.Analysis.OperatorIdeals
open NormalizedTwoCocycle.Extension (inl)
open scoped Classical

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)

local notation "M" => C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift C.datum)

private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology
private local instance : IsTopologicalGroup C.datum.cocycle.Extension :=
  C.datum.adelic_isTopologicalGroup C.levels
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

local notation "P" => KTheory.NumberFieldPlace K
local notation "Γ" => kpSplitCentreRationalSubgroup C.datum C.rationalLift
open Langlands.JacquetLanglands Langlands.GroupScheme
local notation "D" => C.datum
local notation "σ" => C.rationalLift
local notation "N" => AdelicGL.determinantNormOne K (r+1)
local notation "Δ" => adelicDeterminantNormOneRational K (r+1)
local notation "L" => fun w => GeneralLinear (r+1) (KTheory.placeCompletion K w)
local notation "π" => kpSplitCentreQuotientProjection D (Nat.succ_ne_zero r)
variable {Y V : Finset (Global.FinitePlace K)}
  {f : ∀ w : KTheory.NumberFieldPlace K, GeneralLinear (r+1) (KTheory.placeCompletion K w) → ℂ}
  {F : ∀ w, (C.datum.localCocycle w).Extension → ℂ}

variable [T2Space (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
  [LocallyCompactSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
  [SecondCountableTopology (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
  [MeasurableSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
  [BorelSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
  [DiscreteTopology (kpSplitCentreRationalSubgroup C.datum C.rationalLift)]
  {dg : Measure (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)}
  [dg.IsHaarMeasure] [dg.IsMulRightInvariant]
variable [CompactSpace (AdeleQuotient K)]
  {t : KPTraceCentralTest (kpSplitCentreRationalSubgroup C.datum C.rationalLift)}
  [t.μ.IsHaarMeasure] {Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ}
  {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
  (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
local notation "Z" => Subgroup.center C.datum.cocycle.Extension
local notation "H" => Lp ℂ 2 ν
variable (e : ∀ v : HeightOneSpectrum (𝓞 K),
    FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion)
  (S : CuspidalOperatorRealization K r) {B : Set (Submodule ℂ (Lp ℂ 2 ν))}

/-- Summable sector weights of a factored test, whose restriction to the
summands lifting the given source outside `V` sums to `z`. -/
def HasIsolatedTrace (V : Finset (Global.FinitePlace K)) (B : Set (Submodule ℂ H))
    (t : KPTraceCentralTest Γ) (dg : Measure M) (F : ∀ i, (C.datum.localCocycle i).Extension → ℂ)
    (w : B → ℂ) (z : ℂ) : Prop :=
  HasKPSectorWeights hν B t dg F w ∧ Summable w ∧
    HasSum (fun j : B => if C.LiftsOutside e S hν V j.val then w j else 0) z

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
  kpGlobalLiftRationalGroup kpGlobalLiftContinuousGroup kpGlobalLiftSmoothGroup
  kpGlobalLiftFormsGroup kpGlobalLiftStableGroup kpGlobalLiftOperatorGroup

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
open KPSphericalCuspidalFamily Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000
set_option quotPrecheck false
open Filter _root_.MeasureTheory.Measure kpTraceCentreCoordinates GeneralLinearGroupPoints
local notation "δ" => Measure.map (normOneAdelicHomeomorph K (r+1))
  (Measure.haar : Measure (normOneSubgroup K GLG))
local notation "J" => adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
  (kpNumberFieldTamePlaces (K := K) 1) (r+1)
local notation "H₀" => Lp ℂ 2 (canonicalMeasure K GLG)
variable [T2Space (AdelicGL.determinantNormOne K (r+1))]
  [LocallyCompactSpace (AdelicGL.determinantNormOne K (r+1))]
  [SecondCountableTopology (AdelicGL.determinantNormOne K (r+1))]
  [MeasurableSpace (AdelicGL.determinantNormOne K (r+1))]
  [BorelSpace (AdelicGL.determinantNormOne K (r+1))]
  [DiscreteTopology (adelicDeterminantNormOneRational K (r+1))]
  {s : KPTraceCentralTest (adelicDeterminantNormOneRational K (r+1))} [s.μ.IsHaarMeasure]

private local instance (R : CuspidalOperatorRealization K r) :
    CompleteSpace (cuspidalRealizationClosure K r R) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- Isolate the trace of the linear test on the cuspidal closure of `S`.
The sum uses the entire fixed central sector and no local condition inside `V`. -/
theorem HasEllipticMatchingFactors.isolatedTrace {kind : InfiniteMatchKind}
    (hm : C.HasEllipticMatchingFactors Y f F kind)
    (hY : Y ⊆ V) (hu : C.HasOutsideUnits V f F)
    (ho : KPSphericalOrbitalTransferStatement) (hr : 2 ≤ r+1) (hμ : dg.map π = δ)
    (hf : IsKPRestrictedTest J (kpTraceLinearRestriction (Nat.succ_ne_zero r) s.ω) f)
    (hs : IsLinearProduct s.full f) {T : H₀ →L[ℂ] H₀} (hT : kpTraceLinearOperator s.cut T)
    (hne : ν ≠ 0) (hΩ : Continuous Ω)
    (ht : ∀ z : Z, z.val ∈ kpAutomorphicSubgroup C.datum C.rationalLift → Ω z = 1)
    (he : ∀ x, Ω ⟨inl C.datum.cocycle x, C.datum.cocycle.inl_mem_center x⟩ = C.ε.val x)
    (hw : ∀ (z : Z) (y : Subgroup.center M), q z.val = y.val → t.ω y = Ω z)
    (hF : IsKPRestrictedTest C.datum.liftedLevel (kpTraceCoverRestriction C.datum Ω) F)
    (hp : HasKPTestProduct ((q).comp C.datum.coverMap) t.full F)
    {A : H →L[ℂ] H} (hA : t.RealizesCut dg (kpSplitCentreQuotientAction D ν hν) A)
    (hc : IsTraceClass A) (hB : IsKPSectorExpansion hν C.ε.val Ω B)
    (hS : CuspidalPairPoles.IsTrivialOnSplitCentre S) (ha : C.HasTameTargetsOutside e S Ω V) :
    C.HasIsolatedTrace hν e S V B t dg F (fun j => kpDiscreteTraceWeight B A j.val)
      (operatorTrace (kpLinearCompression K r T ⟨S,hS⟩)) := by
  obtain ⟨hδ,hδ'⟩ := kpTraceLinearUnitary.haar (K := K) (r := r)
  have hlin := hT.wordTraces hf hs (hu.linearFixed C hf hs hT)
  have hall := hm.outsideWordTraces C hν hY hu ho hr hμ hf hlin hne hΩ ht he hw hF hp hA hc
  let := discreteTopology_subgroupOf Γ (Subgroup.center M)
  have hsum := hall.isolate C e S Ω hν ha hB he hw hA hc hp (hu.cover C)
  have hroot : ∀ x : rootsOfUnity n K, x ^ n = 1 := fun x => Subtype.ext x.property
  obtain ⟨hw',hz⟩ := hA.sectorWeights (Nat.succ_ne_zero _) C.levels C.proj hroot hB he hw hc hp
  refine ⟨hw',hz.summable,?_⟩
  have htr := kpLinearTraceWeight_apply T (fun _ => 0) 0 ⟨S,hS⟩
  simp only [↓reduceIte] at htr
  rw [← htr]
  simpa only [one_mul, kpLinearClass] using hsum

end Langlands.KazhdanPatterson.KPTraceCoverData
