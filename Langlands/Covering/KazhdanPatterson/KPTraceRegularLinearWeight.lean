import Langlands.Covering.KazhdanPatterson.KPTraceRealizedLinearWeight
import Langlands.Covering.KazhdanPatterson.KPLinearLiftCharacter
import Langlands.Covering.KazhdanPatterson.KPLinearFixedType

/-! # Ordinary trace weight with an extra regular place -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 8192
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Automorphic Langlands.TraceFormula
open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.HarmonicAnalysis
open DiscreteHeckeIsolation GeneralLinearLocalChart ArchimedeanGL GroupSchemeFunctions
open Langlands.Correspondence CompletionPadic

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)
open OperatorDeterminantSlice
variable {K : Type} [Field K] [NumberField K] {r n : ℕ} [NeZero n]
set_option quotPrecheck false
attribute [local instance] kpGlobalLiftRationalGroup kpGlobalLiftContinuousGroup kpGlobalLiftSmoothGroup
  kpGlobalLiftFormsGroup kpGlobalLiftStableGroup kpGlobalLiftOperatorGroup

set_option hygiene false in
local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)

attribute [local instance] kpLinearFactorsCuspidalComplete
open NumberField IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity Classical
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
open GeneralLinearGroupPoints PositiveRealTorus kpTraceCentreCoordinates
open scoped NNReal
local notation "H" => Lp ℂ 2 (canonicalMeasure K GLG)
set_option hygiene false in
local notation "N" => AdelicGL.determinantNormOne K (r+1)
set_option hygiene false in
local notation "δ" => Measure.map (normOneAdelicHomeomorph K (r+1))
  (Measure.haar : Measure (normOneSubgroup K GLG))
private local instance splitMeasurable : MeasurableSpace ℝ≥0ˣ := borel _
private local instance : BorelSpace ℝ≥0ˣ := ⟨rfl⟩
set_option hygiene false in
local notation "L" => fun p : Global.FinitePlace K => (HeightOneSpectrum.adicAbv K p).Completion
set_option hygiene false in
local notation "M" => fun p : Global.FinitePlace K => GeneralLinear (r + 1) (L p)

private local instance (p : Global.FinitePlace K) : MeasurableSpace (M p) := borel _
private local instance (p : Global.FinitePlace K) : BorelSpace (M p) := ⟨rfl⟩
private local instance (p : Global.FinitePlace K) : T2Space (M p) := LocalFieldTopology.generalLinear_t2Space _ _
private local instance (p : Global.FinitePlace K) : LocallyCompactSpace (M p) :=
  LocalFieldTopology.generalLinear_locallyCompactSpace _ _
private local instance (p : Global.FinitePlace K) : TotallyDisconnectedSpace (M p) :=
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace _ _

open Filter Langlands.ClassFieldTheory.Global.Artin
set_option hygiene false in
local notation "Y" => fun w => GeneralLinear (r+1) (KTheory.placeCompletion K w)
open scoped KPTracePlace
attribute [local instance] trivialCoefficientAction
namespace KPTraceCoverData
variable {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
  (V : Finset (Global.FinitePlace K)) (d : ∀ v : V, C.Component v.val)
local notation "Z" => KTheory.NumberFieldPlace K
local notation "B" => fun w => NormalizedTwoCocycle.Extension (C.datum.localCocycle w)
local notation "Δ" => adelicDeterminantNormOneRational K (r+1)


local notation "u" => kpTraceCompletion (K := K)
local notation "hu" => kpTraceCompletion.continuous (K := K)

section Local
variable [CompactSpace (AdeleQuotient K)] (S : KPLinearIndex K r)
  {v : Global.FinitePlace K} (a : C.Component v)

/-- Normalized trace of the actual local component. The component determining
local coordinates and measures need not represent this local isomorphism class. -/
def modelWeight (x : (C.tracePlace a).Test) : ℂ :=
  letI : (show Measure (M v) from (C.tracePlace a).μ).IsHaarMeasure :=
    inferInstanceAs (C.tracePlace a).μ.IsHaarMeasure
  (C.tracePlace a).factor * Character.distribution (show Measure (M v) from (C.tracePlace a).μ)
    (kpLinearModel S v u hu) (kpLinearModel_admissible S v u hu) x.1

theorem modelWeight_twist (s : (C.tracePlace a).TwistedModel)
    (h : C.RealizedTwist S.val (kpTraceCompletion v) a s) (x : (C.tracePlace a).Test) :
    C.modelWeight S a x = (C.tracePlace a).twistedLinear s x := by
  obtain ⟨j⟩ := IsCuspidalRealizationLocalComponent.equiv_of_same_class rfl
    (kpLinearModel_component S v u hu) h.2.2.2.2.1 (kpLinearModel_irreducible S v u hu) h.2.1
  let : (show Measure (M v) from (C.tracePlace a).μ).IsHaarMeasure :=
    inferInstanceAs (C.tracePlace a).μ.IsHaarMeasure
  unfold modelWeight KPTracePlace.twistedLinear
  rw [Character.distribution_eq_of_equiv (show Measure (M v) from (C.tracePlace a).μ)
    (kpLinearModel_admissible S v u hu) s.ha j]
  rfl

/-- Separate one place and identify every other factor by its realized twist. -/
theorem prod_modelWeight {J : Type} [Fintype J] (e : Option J ≃ ↥V)
    (s : ∀ i : J, (C.tracePlace (d (e (some i)))).TwistedModel)
    (hs : ∀ i : J, C.RealizedTwist S.val (kpTraceCompletion (e (some i)).val) (d (e (some i))) (s i))
    (x : ∀ v : V, (C.tracePlace (d v)).Test) :
    (∏ v : V, C.modelWeight S (d v) (x v)) = C.modelWeight S (d (e none)) (x (e none)) *
      ∏ i : J, (C.tracePlace (d (e (some i)))).twistedLinear (s i) (x (e (some i))) := by
  rw [← Equiv.prod_comp e (fun v : V => C.modelWeight S (d v) (x v)), Fintype.prod_option]
  congr 1
  exact Finset.prod_congr rfl fun i _ => C.modelWeight_twist S _ (s i) (hs i) _
end Local

/-- Class weight with a regular test place and realized twists elsewhere.
The scale is independent of the local representations, the tests, and the
choice of the exceptional place. -/
def RegularLinearWeightStatement : Prop :=
  ∀ [CompactSpace (AdeleQuotient K)] [MeasurableSpace N] [BorelSpace N]
    [LocallyCompactSpace N] [SecondCountableTopology N] [(δ).IsHaarMeasure]
    [_ms : ∀ w : Z, MeasurableSpace (Subgroup.center ((Y) w))]
    [∀ w : Z, MeasurableSpace (Subgroup.center (B w))]
    (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure] (b : ℂ) (_hb : b ≠ 0)
    (t₀ : KPTraceCentralTest Δ) [t₀.μ.IsHaarMeasure]
    (m : ∀ w : Z, Measure (Subgroup.center ((Y) w))) (a : V → ℝ≥0)
    [∀ w, BorelSpace (Subgroup.center ((Y) w))] [∀ w, (m w).IsHaarMeasure],
    (∀ v, 0 < a v) →
    let μL : ∀ v : V, Measure (M v.val) := fun v => (C.tracePlace (d v)).μ
    letI : ∀ v, (μL v).IsHaarMeasure := fun v => inferInstanceAs (C.tracePlace (d v)).μ.IsHaarMeasure
    let R := kpTraceLinearDistributionScale α b t₀ V m a μL / ∏ v : V, (C.tracePlace (d v)).factor
    R ≠ 0 ∧ ∀ (S : KPLinearIndex K r) (χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ),
    S.val.HasCentralCharacter χ →
    (∀ v ∉ V, ∃ φ : S.val.realization.Space, φ ≠ 0 ∧
      ∀ k ∈ FiniteAdelicGL.localIntegral K (r+1) v, S.val.realization.localRepresentation v k φ = φ) →
    ∀ {p : ∀ w : Z, Measure (Subgroup.center (B w))}
      {ξ : ∀ w : Z, Subgroup.center ((Y) w) →* ℂˣ} {η₀ : ∀ w : Z, Subgroup.center (B w) →* ℂˣ}
      {F : ∀ w : Z, (Y) w → ℂ} {U : ∀ w : Z, B w → ℂ},
    C.TameOutside m p ξ η₀ (V.disjSum Finset.univ) F U →
    (letI := C.topology; kpTraceTensorFactors C.datum C.ε.val F U) →
    kpTraceLinearRegularity F →
    ∀ (x : ∀ v : V, (C.tracePlace (d v)).Test), (∀ v : V, F (.inl v.val) = C.selectedLinear (d v) (a v) (x v)) →
    ∀ (g : SmoothCompactKernel K (r+1)), (∀ y, g.val.val y = ∏ w : NumberField.InfinitePlace K,
      F (.inr w) (Matrix.GeneralLinearGroup.map (kpInfiniteAdeleEval w) y)) →
    ∀ {J : Type} [Fintype J] (e : Option J ≃ ↥V)
      (s : ∀ i : J, (C.tracePlace (d (e (some i)))).TwistedModel),
    (∀ i : J, C.RealizedTwist S.val (kpTraceCompletion (e (some i)).val) (d (e (some i))) (s i)) →
    ∀ P : H →L[ℂ] H, kpTraceLinearOperator (kpTraceCutoffAverage (Subgroup.center N).subtype
      (kpTraceCuspidalCharacter r χ) t₀.μ t₀.w (kpTraceAdelicLinearTest (Nat.succ_ne_zero r) n α b F)) P →
    linearClassWeight P (kpLinearClass S) = R *
      (C.modelWeight S (d (e none)) (x (e none)) *
       (∏ i : J, (C.tracePlace (d (e (some i)))).twistedLinear (s i) (x (e (some i)))) *
         operatorTrace (kpLinearInfiniteOperator S g))

theorem regularLinearWeight : C.RegularLinearWeightStatement V d := by
  let := C.topology
  let := C.group
  let := kpTraceNormOneRational_discrete K (r+1)
  let := discreteTopology_subgroupOf Δ (Subgroup.center N)
  obtain ⟨hT,_,_,_,_,_,hA,_⟩ := C.tensorTopology (Nat.succ_ne_zero r)
  let : T2Space N := Topology.IsEmbedding.subtypeVal.t2Space
  intro _ _ _ _ _ _ ms _ α _ b hb t₀ _ m a _ _ ha μL R
  let : ∀ v, (μL v).IsHaarMeasure := fun v => inferInstanceAs (C.tracePlace (d v)).μ.IsHaarMeasure
  have hp : (∏ v : V, (C.tracePlace (d v)).factor) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v _ =>
    kpTraceTransferFactor_ne_zero (F := (C.tracePlace (d v)).F) (n := n) (r+1) c
  constructor
  · exact div_ne_zero (kpTraceLinearDistributionScale_ne_zero α b t₀ V m a μL hb ha) hp
  intro S χ hχ hout p ξ η₀ F U ht hF hreg x hx g hg J _ e s hs P hP
  obtain ⟨hC,hK⟩ := kpTrace_linearTensor_test n hF.1 hF.2.1 hF.2.2.1
  obtain ⟨hcont,hcomp⟩ := kpTraceNormalizedSplit_test
    (ContinuousMulEquiv.symm (kpTraceNormSplit (K := K) (Nat.succ_ne_zero r))) α b hC hK
  let t : KPTraceCentralTest Δ :=
    ⟨kpTraceAdelicLinearTest (Nat.succ_ne_zero r) n α b F,hcont,hcomp,kpTraceCuspidalCharacter r χ,
      kpTraceLinearCharacter_continuous (Nat.succ_pos r) (centralIdeleCharacter K χ).continuous,
      kpTraceLinearCharacter_trivial (Nat.succ_pos r) (centralIdeleCharacter_principal K χ),
      t₀.μ,t₀.invariant,t₀.finite,t₀.w,t₀.cutoff⟩
  have he := kpTraceLinearOperator.distribution α b t V m a μL n S hχ rfl (P := P) hP
    (F := F) rfl hF.1 hF.2.1 hF.2.2.1 hreg g (fun v => (x v).1)
    (fun v y => congrFun (hx v) y)
    (fun v hv => (ht (.inl v) (fun h => hv (Finset.inl_mem_disjSum.mp h))).2.2.2.1)
    hg hout kpTraceCompletion (fun v => (kpTraceCompletion.continuous v).1)
    (fun v y => (adicComparison v).symm_apply_eq.mpr (adicComparison_algebraMap v y).symm)
    _ (fun v => kpLinearModel S v.val u hu) (fun v => kpLinearModel_admissible S v.val u hu)
    (fun v => kpLinearModel_irreducible S v.val u hu) (fun v => kpLinearModel_component S v.val u hu)
  rw [kpTraceLinearDistributionScale_congr α b t V m a μL t₀ rfl] at he
  rw [he, ← C.prod_modelWeight V d S e s hs x]
  unfold modelWeight
  rw [Finset.prod_mul_distrib, mul_assoc, ← mul_assoc (R) (∏ v : V, (C.tracePlace (d v)).factor)]
  exact congrArg (· * _) (div_mul_cancel₀ _ hp).symm

end KPTraceCoverData
end Langlands.KazhdanPatterson
