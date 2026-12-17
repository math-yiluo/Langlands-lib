import Langlands.Covering.KazhdanPatterson.KPTraceLinearDistribution
import Langlands.Covering.KazhdanPatterson.KPTraceTensorDescent
import Langlands.Covering.KazhdanPatterson.KPFixedCentreSourceCoordinates

/-! # A common linear weight for all selected test functions -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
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

variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {r : ℕ}
private local instance (p : Global.FinitePlace K) : TotallyDisconnectedSpace (PlaceGroupPoints K
    (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)) (.inr p)) :=
  GeneralLinearLocalChart.totallyDisconnectedSpace K r p

open OperatorDeterminantSlice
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
local notation "hGL" => isConnectedReductive_generalLinear K (Fin (r + 1))
local notation "H" => Lp ℂ 2 (canonicalMeasure K GLG)
set_option hygiene false in
local notation "N" => AdelicGL.determinantNormOne K (r+1)
set_option hygiene false in
local notation "δ" => Measure.map (normOneAdelicHomeomorph K (r+1))
  (Measure.haar : Measure (normOneSubgroup K GLG))
private local instance splitMeasurable : MeasurableSpace ℝ≥0ˣ := borel _
private local instance : BorelSpace ℝ≥0ˣ := ⟨rfl⟩
variable [T2Space N] [LocallyCompactSpace N] [SecondCountableTopology N]
  [MeasurableSpace N] [BorelSpace N] [(δ).IsHaarMeasure]
  (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure] (c : ℂ)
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
local notation "I" => fun w => GeneralLinearGroup.integralSubgroup (Fin (r+1)) (kpNumberFieldIntegralRings (K := K) w)
variable (V : Finset (Global.FinitePlace K))
  [ms : ∀ w : KTheory.NumberFieldPlace K, MeasurableSpace (Subgroup.center ((Y) w))]
  (m : ∀ w, Measure (Subgroup.center ((Y) w))) (a : V → ℝ≥0)
  (μL : ∀ v : V, Measure (GeneralLinear (r+1) (HeightOneSpectrum.adicAbv K v.val).Completion)) [∀ v, (μL v).IsHaarMeasure]
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 400000
open KPTraceCoverData
local notation "Γ" => adelicDeterminantNormOneRational K (r+1)
variable (n : ℕ) [NeZero n]
local notation "J" => adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
  (kpNumberFieldTamePlaces (K := K) n) (r+1)

/-- A fixed scalar separates all the linear cut traces into the prescribed
finite distribution and the ordinary trace at infinity. -/
def KPTraceLinearWeight (S : KPLinearIndex K r) (χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ)
    (ν : Measure (Subgroup.center N)) (w : Subgroup.center N → ℂ)
    (D : (∀ v : V, SchwartzBruhat (M v.val)) → ℂ) (s : ℂ) : Prop :=
  ∀ {F : ∀ i, (Y) i → ℂ}, (∀ i, Continuous (F i)) → (∀ i, HasCompactSupport (F i)) →
    (∀ᶠ i in cofinite, ∀ x, F i x = if x ∈ (J) i then 1 else 0) → kpTraceLinearRegularity F →
    ∀ (g : SmoothCompactKernel K (r+1)) (f : ∀ v : V, SchwartzBruhat (M v.val)),
    (∀ v : V, F (.inl v.val) = (a v : ℂ) • (f v : (Y) (.inl v.val) → ℂ)) →
    (∀ v ∉ V, F (.inl v) = @scaledLinearUnit K _ _ r v (ms (.inl v)) (m (.inl v))) →
    RealizesKPSourceKernel F g →
    let X := kpTraceAdelicLinearTest (Nat.succ_ne_zero r) n α c F
    Continuous X → HasCompactSupport X → ∀ {P : H →L[ℂ] H},
    kpTraceLinearOperator (kpTraceCutoffAverage (Subgroup.center N).subtype
      (kpTraceCuspidalCharacter r χ) ν w X) P →
    linearClassWeight P (kpLinearClass S) = s * (D f * operatorTrace (kpLinearInfiniteOperator S g))

/-- The scale is independent of the tensor by congruence in the central
measure. A zero reference test fixes it even before any test is chosen. -/
theorem exists_kpTraceLinearWeight [T2Space (AdelicGL K (r+1))] [∀ w, T2Space ((Y) w)]
    [∀ w, BorelSpace (Subgroup.center ((Y) w))] [∀ w, (m w).IsHaarMeasure]
    (hc : c ≠ 0) (ha : ∀ v, 0 < a v)
    (S : KPLinearIndex K r) {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} (hχ : S.val.HasCentralCharacter χ)
    (hφ : kpTraceRationalCharacter Γ (kpTraceCuspidalCharacter r χ))
    (ν : Measure (Subgroup.center N)) [ν.IsHaarMeasure] {w : Subgroup.center N → ℂ}
    (hw : kpTraceCutoff ((Γ).subgroupOf (Subgroup.center N)) w)
    (hs : ∀ v ∉ V, ∃ φ : S.val.realization.Space, φ ≠ 0 ∧
      ∀ k ∈ FiniteAdelicGL.localIntegral K (r+1) v, S.val.realization.localRepresentation v k φ = φ)
    (j : ∀ v : Global.FinitePlace K, FiniteCompletion K v ≃+* L v) (hj : ∀ v, Continuous (j v))
    (hjK : ∀ v (x : K), j v (algebraMap K (FiniteCompletion K v) x) = algebraMap K (L v) x)
    (W : V → Type) [∀ v, AddCommGroup (W v)] [∀ v, Module ℂ (W v)]
    (π : ∀ v : V, Representation ℂ (M v.val) (W v)) (hπ : ∀ v, IsAdmissible (π v))
    (hir : ∀ v, (π v).IsIrreducible)
    (h : ∀ v, IsCuspidalRealizationLocalComponent S.val v.val
      ((π v).comp (Matrix.GeneralLinearGroup.map (j v.val).toRingHom))) :
    ∃ s : ℂ, s ≠ 0 ∧ KPTraceLinearWeight α c V m a n S χ ν w
      (fun f => ∏ v : V, Character.distribution (μL v) (π v) (hπ v) (f v)) s := by
  let := kpTraceNormOneRational_discrete K (r+1)
  let := discreteTopology_subgroupOf Γ (Subgroup.center N)
  let t₀ := hφ.test ν hw (continuous_zero : Continuous (0 : N → ℂ)) HasCompactSupport.zero
  have : t₀.μ.IsHaarMeasure := inferInstanceAs ν.IsHaarMeasure
  refine ⟨_,kpTraceLinearDistributionScale_ne_zero α c t₀ V m a μL hc ha,?_⟩
  intro F hF hk ht hr g f hi ho hg X hX hXk P hP
  let t := hφ.test ν hw hX hXk
  rw [kpTraceLinearDistributionScale_congr α c t₀ V m a μL t rfl]
  exact kpTraceLinearOperator.distribution α c t V m a μL n S hχ rfl hP (F := F) rfl hF hk ht hr g f
    (fun v y => congrFun (hi v) y) ho (fun y => (hg y).symm) hs j hj hjK W π hπ hir h

end Langlands.KazhdanPatterson
