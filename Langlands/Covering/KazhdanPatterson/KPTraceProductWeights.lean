import Langlands.Covering.KazhdanPatterson.KPTraceRegularLinearWeight
import Langlands.Covering.KazhdanPatterson.KPTraceRealizedCoverWeight

/-! # Weight factors for product comparisons on one finite set -/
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

/-- Ordinary class weight as a product of the actual local distributions,
including at the distinguished place. -/
def ProductLinearWeight [CompactSpace (AdeleQuotient K)] [MeasurableSpace N]
    [∀ i : Z, MeasurableSpace (Subgroup.center ((Y) i))]
    (α : Measure ℝ≥0ˣ) (ν : Measure (Subgroup.center N)) (b : ℂ)
    (w : Subgroup.center N → ℂ) (m : ∀ i : Z, Measure (Subgroup.center ((Y) i))) (a : V → ℝ≥0)
    (S : KPLinearIndex K r) (χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ) (l : ℂ) : Prop :=
  ∀ [∀ i : Z, MeasurableSpace (Subgroup.center (B i))]
    {p : ∀ i : Z, Measure (Subgroup.center (B i))}
    {ξ : ∀ i : Z, Subgroup.center ((Y) i) →* ℂˣ} {η₀ : ∀ i : Z, Subgroup.center (B i) →* ℂˣ}
    {F : ∀ i : Z, (Y) i → ℂ} {U : ∀ i : Z, B i → ℂ},
    C.TameOutside m p ξ η₀ (V.disjSum Finset.univ) F U →
    (letI := C.topology; kpTraceTensorFactors C.datum C.ε.val F U) →
    kpTraceLinearRegularity F →
    ∀ (x : ∀ v : V, (C.tracePlace (d v)).Test), (∀ v : V, F (.inl v.val) = C.selectedLinear (d v) (a v) (x v)) →
    ∀ (g : SmoothCompactKernel K (r+1)), (∀ y, g.val.val y = ∏ i : NumberField.InfinitePlace K,
      F (.inr i) (Matrix.GeneralLinearGroup.map (kpInfiniteAdeleEval i) y)) →
    ∀ P : H →L[ℂ] H, kpTraceLinearOperator (kpTraceCutoffAverage (Subgroup.center N).subtype
      (kpTraceCuspidalCharacter r χ) ν w (kpTraceAdelicLinearTest (Nat.succ_ne_zero r) n α b F)) P →
    linearClassWeight P (kpLinearClass S) = l *
      ((∏ v : V, C.modelWeight S (d v) (x v)) * operatorTrace (kpLinearInfiniteOperator S g))

/-- The auxiliary central test only records the central measure and cutoff. -/
def productReference [MeasurableSpace N] (ν : Measure (Subgroup.center N)) [ν.IsHaarMeasure]
    (w : Subgroup.center N → ℂ) (hw : kpTraceCutoff ((Δ).subgroupOf (Subgroup.center N)) w) :
    KPTraceCentralTest Δ :=
  ⟨0,continuous_const,HasCompactSupport.zero,1,continuous_const,fun _ _ => rfl,ν,
    inferInstance,inferInstance,w,hw⟩

theorem productLinearWeight [CompactSpace (AdeleQuotient K)] [MeasurableSpace N] [BorelSpace N]
    [LocallyCompactSpace N] [SecondCountableTopology N] [(δ).IsHaarMeasure]
    [∀ i : Z, MeasurableSpace (Subgroup.center ((Y) i))]
    (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure] (ν : Measure (Subgroup.center N)) [ν.IsHaarMeasure]
    (b : ℂ) (hb : b ≠ 0) (w : Subgroup.center N → ℂ) (hw : kpTraceCutoff ((Δ).subgroupOf (Subgroup.center N)) w)
    (m : ∀ i : Z, Measure (Subgroup.center ((Y) i))) (a : V → ℝ≥0)
    [∀ i, BorelSpace (Subgroup.center ((Y) i))] [∀ i, (m i).IsHaarMeasure] (ha : ∀ v, 0 < a v)
    (S : KPLinearIndex K r) (χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ) (hχ : S.val.HasCentralCharacter χ)
    (ho : ∀ v ∉ V, ∃ φ : S.val.realization.Space, φ ≠ 0 ∧
      ∀ k ∈ FiniteAdelicGL.localIntegral K (r+1) v, S.val.realization.localRepresentation v k φ = φ)
    (k : V) (hs : ∀ v : V, v ≠ k → ∃ t, C.RealizedTwist S.val (kpTraceCompletion v.val) (d v) t) :
    let μL : ∀ v : V, Measure (M v.val) := fun v => (C.tracePlace (d v)).μ
    letI : ∀ v, (μL v).IsHaarMeasure := fun v => inferInstanceAs (C.tracePlace (d v)).μ.IsHaarMeasure
    let l := kpTraceLinearDistributionScale α b (productReference ν w hw) V m a μL /
      ∏ v : V, (C.tracePlace (d v)).factor
    l ≠ 0 ∧ C.ProductLinearWeight V d α ν b w m a S χ l := by
  intro μL l
  let := C.topology
  let : ∀ i : Z, MeasurableSpace (Subgroup.center (B i)) := fun _ => borel _
  have : (productReference ν w hw).μ.IsHaarMeasure := inferInstanceAs ν.IsHaarMeasure
  have h := C.regularLinearWeight V d α b hb (productReference ν w hw) m a ha
  refine ⟨h.1,?_⟩
  intro ms p ξ η₀ F U ht hF hreg x hx g hg P hP
  let J := {v : V // v ≠ k}
  obtain ⟨e,he⟩ : ∃ e : Option J ≃ ↥V, e none = k :=
    ⟨_,((Equiv.optionSubtype k).symm (Equiv.refl J)).property⟩
  choose t ht' using fun j : J => hs (e (some j)) (by rw [← he]; exact e.injective.ne (by simp))
  have h' := C.regularLinearWeight V d α b hb (productReference ν w hw) m a ha
  rw [C.prod_modelWeight V d S e t ht' x]
  exact h'.2 S χ hχ ho ht hF hreg x hx g hg e t ht' P hP

#check ProductLinearWeight
end KPTraceCoverData
end Langlands.KazhdanPatterson
