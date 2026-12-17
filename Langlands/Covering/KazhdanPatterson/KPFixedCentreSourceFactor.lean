import Langlands.Covering.KazhdanPatterson.KPFixedCentreSourceAction
import Langlands.Covering.KazhdanPatterson.KPFixedCentreIndexedFactor
import Langlands.Covering.KazhdanPatterson.KPFixedCentreRestrictedAverages

/-! # Factoring the compressed source trace into ordinary local traces -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory QuotientIntegration BaseChange TraceFormula
open scoped Classical RestrictedProduct CompactlySupported
open _root_.MeasureTheory Global Automorphic CompletionPadic Langlands.Unramified
open Langlands.BaseChange Langlands.Correspondence Langlands.TraceFormula

attribute [local instance] kpGlobalLiftRationalGroup kpGlobalLiftContinuousGroup kpGlobalLiftSmoothGroup
  kpGlobalLiftFormsGroup kpGlobalLiftStableGroup kpGlobalLiftOperatorGroup

variable {K : Type} [Field K] [NumberField K]
  {r : ℕ}
open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Analysis Langlands.Analysis.OperatorIdeals
open GroupSchemeFunctions DiscreteHeckeIsolation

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
local notation "H" => Lp ℂ 2 (canonicalMeasure K GLG)
open Filter _root_.MeasureTheory.Measure kpTraceCentreCoordinates GeneralLinearGroupPoints
open scoped NNReal
local notation "N" => AdelicGL.determinantNormOne K (r+1)
open JacquetLanglands
local notation "Δ" => adelicDeterminantNormOneRational K (r+1)
local notation "δ" => Measure.map (normOneAdelicHomeomorph K (r+1))
  (Measure.haar : Measure (normOneSubgroup K GLG))
local notation "J" => adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
  (kpNumberFieldTamePlaces (K := K) 1) (r+1)
local notation "P" => kpTraceLinearQuotient (K := K) (Nat.succ_ne_zero r)
open NumberField IsDedekindDomain GlobalClassFieldTheory.Reciprocity
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
variable [CompactSpace (AdeleQuotient K)]
  (S : CuspidalOperatorRealization K r) (hS : CuspidalPairPoles.IsTrivialOnSplitCentre S)
local notation "X" => cuspidalRealizationClosure K r S
private local instance : CompleteSpace X := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
open HarmonicAnalysis KTheory
open private linear_open from Langlands.Covering.KazhdanPatterson.KPFixedCentreLinearProduct
open private continuous_insert from Langlands.Covering.KazhdanPatterson.KPFixedCentreRestrictedAverages
local notation "V" => KTheory.NumberFieldPlace K
local notation "L" => fun w => GeneralLinear (r+1) (KTheory.placeCompletion K w)
local notation "I" => Global.FinitePlace K
local notation "G" => fun v => GeneralLinear (r+1) (HeightOneSpectrum.adicAbv K v).Completion
local notation "ξ" => kpTraceLinearRestriction (K := K) (Nat.succ_ne_zero r)
private local instance (w : KTheory.NumberFieldPlace K) :
    MeasurableSpace (GeneralLinear (r+1) (KTheory.placeCompletion K w)) := borel _
private local instance (w : KTheory.NumberFieldPlace K) :
    BorelSpace (GeneralLinear (r+1) (KTheory.placeCompletion K w)) := ⟨rfl⟩
private local instance (v : Global.FinitePlace K) :
    MeasurableSpace (GeneralLinear (r+1) (HeightOneSpectrum.adicAbv K v).Completion) := borel _
private local instance (v : Global.FinitePlace K) :
    BorelSpace (GeneralLinear (r+1) (HeightOneSpectrum.adicAbv K v).Completion) := ⟨rfl⟩
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  LocalFieldTopology.generalLinear_secondCountableTopology

variable [MeasurableSpace (AdelicGL.determinantNormOne K (r+1))]

/-- A single coefficient for every ordinary cut with specified central data,
fixed averaged factors off `Y`, and given local models at `Y`. -/
def HasKPSourceFactor (ω : Subgroup.center N →* ℂˣ) (τ : Measure (Subgroup.center N))
    (m : ∀ w : V, Measure (Subgroup.center ((L) w))) (F : ∀ w : V, (L) w → ℂ) (Y : Finset I)
    (μ : ∀ v : I, Measure ((G) v)) [∀ v, (μ v).IsHaarMeasure]
    {U : I → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]
    (π : ∀ v, Representation ℂ ((G) v) (U v)) (hπ : ∀ v, IsAdmissible (π v)) (c : ℂ) : Prop :=
  ∀ (a : ∀ v : Y, SchwartzBruhat ((G) v.val)) (f : ∀ w : V, (L) w → ℂ) (s : KPTraceCentralTest Δ)
      (T : H →L[ℂ] H),
    (∀ v : Y, f (.inl v.val) = centerAverage (m (.inl v.val)) (ξ ω (.inl v.val)) (a v)) →
    (∀ v ∉ Y, f (.inl v) = F (.inl v)) → (∀ v, f (.inr v) = F (.inr v)) →
    s.ω = ω → s.μ = τ → IsKPRestrictedTest J (ξ ω) f → KPTraceCoverData.IsLinearProduct s.full f →
    kpTraceLinearOperator s.cut T → operatorTrace (kpLinearCompression K r T ⟨S,hS⟩) =
      (∏ v : Y, Character.distribution (μ v.val) (π v.val) (hπ v.val) (a v)) * c

variable [BorelSpace (AdelicGL.determinantNormOne K (r+1))]

omit [CompactSpace (AdeleQuotient K)] in
/-- Realize each restricted tuple with the character and measure of `t`. -/
theorem kpTraceLinear_fullProducts (t : KPTraceCentralTest Δ) [t.μ.IsHaarMeasure] :
    HasKPFullProducts P t (ξ t.ω) := by
  intro f hf
  obtain ⟨s,hm,hw,hs,_⟩ := exists_kpTraceLinearProduct (Nat.succ_ne_zero r) t.ω t.continuous_char
    t.trivial hf t.μ
  exact ⟨s,hw.symm,hm.symm,hs.quotient (Nat.succ_ne_zero r) t.continuous_char hf⟩

variable [SecondCountableTopology (AdelicGL.determinantNormOne K (r+1))]
  [LocallyCompactSpace (AdelicGL.determinantNormOne K (r+1))] [T2Space (AdelicGL.determinantNormOne K (r+1))]

/-- Factor all available compressed traces at once, without requiring a
nonzero reference trace. -/
theorem kpSourceAction.exists_factor (e : ∀ v : I, FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion)
    (he : ∀ v, Continuous (e v)) (heK : ∀ v (x : K), e v (algebraMap K (FiniteCompletion K v) x) =
      algebraMap K (HeightOneSpectrum.adicAbv K v).Completion x)
    (ω : Subgroup.center N →* ℂˣ) (τ : Measure (Subgroup.center N)) [τ.IsHaarMeasure]
    (m : ∀ w : V, Measure (Subgroup.center ((L) w))) [∀ w, (m w).IsHaarMeasure]
    (F : ∀ w : V, (L) w → ℂ) (Y : Finset I) (μ : ∀ v : I, Measure ((G) v)) [∀ v, (μ v).IsHaarMeasure]
    {U : I → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]
    (π : ∀ v, Representation ℂ ((G) v) (U v)) (hπ : ∀ v, IsAdmissible (π v))
    (hi : ∀ v, (π v).IsIrreducible) (his : ∀ v, IsCuspidalRealizationLocalComponent S v
      ((π v).comp (Matrix.GeneralLinearGroup.map (e v).toRingHom))) :
    ∃ c, HasKPSourceFactor S hS ω τ m F Y μ π hπ c := by
  by_cases hex : ∃ (f : ∀ w : V, (L) w → ℂ) (t : KPTraceCentralTest Δ),
      (∀ v ∉ Y, f (.inl v) = F (.inl v)) ∧ (∀ v, f (.inr v) = F (.inr v)) ∧
      t.ω = ω ∧ t.μ = τ ∧ IsKPRestrictedTest J (ξ ω) f
  · obtain ⟨f,t,hout,hinf,rfl,rfl,hf⟩ := hex
    let := kpTraceNormOneRational_discrete K (r+1)
    let := discreteTopology_subgroupOf Δ (Subgroup.center N)
    obtain ⟨hδ,hδ'⟩ := kpTraceLinearUnitary.haar (K := K) (r := r)
    have hop := linear_open (K := K) (Nat.succ_ne_zero r)
    have hω : ∀ w, Continuous (ξ t.ω w) := fun w => t.continuous_char.comp
      ((hop.continuous.comp ((continuous_insert J w).comp continuous_subtype_val)).subtype_mk _)
    have : ∀ w, (m w).IsMulRightInvariant := by
      intro w
      constructor
      intro z
      have he : (fun y : Subgroup.center ((L) w) => y * z) = fun y => z * y :=
        funext fun y => Subtype.ext (Subgroup.mem_center_iff.mp z.property y.val)
      rw [he, map_mul_left_eq_self]
    have : ∀ v, (μ v).IsMulRightInvariant := fun v =>
      ModularCharacter.isMulRightInvariant_of_modularCharacter_eq_one
        (BaseChange.modularCharacterFun_generalLinear (HeightOneSpectrum.adicAbv K v).Completion (r+1)) (μ v)
    let i : Y ↪ V := ⟨fun v => Sum.inl v.val, Sum.inl_injective.comp Subtype.val_injective⟩
    have : ∀ v : Y, LocallyCompactSpace ((L) (i v)) := fun v =>
      inferInstanceAs (LocallyCompactSpace ((G) v.val))
    have : ∀ v : Y, SecondCountableTopology ((L) (i v)) := fun v =>
      inferInstanceAs (SecondCountableTopology ((G) v.val))
    have : ∀ v : Y, TotallyDisconnectedSpace ((L) (i v)) := fun v =>
      inferInstanceAs (TotallyDisconnectedSpace ((G) v.val))
    have : ∀ v : Y, T2Space ((L) (i v)) := fun v => inferInstanceAs (T2Space ((G) v.val))
    let η : ∀ v : Y, Measure ((L) (i v)) := fun v => μ v.val
    have : ∀ v, (η v).IsHaarMeasure := fun v => inferInstanceAs (μ v.val).IsHaarMeasure
    have : ∀ v, (η v).IsMulRightInvariant := fun v => inferInstanceAs (μ v.val).IsMulRightInvariant
    let d₀ : DecidableEq V := inferInstance
    have hsep (v : Y) (d : DecidableEq V) : letI := d
        RestrictedTensor.OccurrencesSeparate (kpSourceAction S hS)
          ((P).comp (RestrictedProduct.mulSingleMonoidHom J (i v))) (π v.val) := by
      have hd : d = d₀ := Subsingleton.elim _ _
      subst d
      exact kpSourceAction.separates S hS v.val (e v.val) (he v.val) (heK v.val) (π v.val) (his v.val)
    obtain ⟨c,hc⟩ := (kpTraceLinear_fullProducts t).exists_indexed_factor hf (kpSourceAction S hS)
      (kpSourceAction.norm S hS) (kpSourceAction.continuous S hS) (kpSourceAction.rational S hS)
      hop.continuous hop.surjective δ i m hω η (U := fun v => U v.val)
      (fun v => π v.val) (fun v => hπ v.val) (fun v => hi v.val)
      (fun v => hsep v (fun _ _ => Classical.propDecidable _))
    refine ⟨c,?_⟩
    intro a g s T hon ho hi hw hm hg hs hT
    refine hc a g _ hon ?_ ?_
    · intro w hw'
      cases w with
      | inr v => exact (hi v).trans (hinf v).symm
      | inl v =>
        have hv : v ∉ Y := fun hv => hw' ⟨⟨v,hv⟩,rfl⟩
        exact (ho v hv).trans (hout v hv).symm
    obtain ⟨u,B,hu,hb,hprod,hcut,htr,heq⟩ := kpSourceAction.traceValue S hS (hw.symm ▸ hg) hs hT
    exact ⟨u,B,hw.symm.trans hu,hm.symm.trans hb,hprod,hcut,htr,heq⟩
  · refine ⟨0,?_⟩
    intro a g s T hon ho hi hw hm hg hs hT
    exact (hex ⟨g,s,ho,hi,hw,hm,hg⟩).elim

end Langlands.KazhdanPatterson
