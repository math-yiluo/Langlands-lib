import Langlands.Covering.KazhdanPatterson.KPFixedCentreSourceFactor
import Langlands.Covering.KazhdanPatterson.KPTraceCuspidalCharacter
import Langlands.Covering.KazhdanPatterson.KPFixedCentreSummandBlock

/-! # Detecting a nonzero coefficient using only the source representation -/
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

/-- The central cutoff in its own character has strictly positive mass. -/
theorem KPTraceCentralTest.cutScalar_self_ne_zero {M : Type*} [Group M] [TopologicalSpace M]
    [IsTopologicalGroup M] [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M] {Γ : Subgroup M} (t : KPTraceCentralTest Γ)
    [DiscreteTopology (Γ.subgroupOf (Subgroup.center M))] [t.μ.IsHaarMeasure] :
    t.cutScalar t.ω ≠ 0 := by
  have hd : IsDiscrete ((Γ.subgroupOf (Subgroup.center M)) : Set (Subgroup.center M)) :=
    isDiscrete_iff_discreteTopology.mpr inferInstance
  have : SecondCountableTopology (Subgroup.center M) := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have hZ : IsClosed (Subgroup.center M : Set M) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  have : LocallyCompactSpace (Subgroup.center M) := hZ.locallyCompactSpace
  have hv := t.cutoff.volume_pos t.μ hd (NeZero.ne _)
  rw [t.cutScalar_self, t.cutoff.volume t.μ hd]
  exact_mod_cast hv.ne'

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

/-- A detection uses a nonzero trace value on the source itself, with
prescribed complement. The ambient action need not be trace class. -/
def HasKPSourceDetection (ω : Subgroup.center N →* ℂˣ) (τ : Measure (Subgroup.center N))
    (m : ∀ w : V, Measure (Subgroup.center ((L) w))) (F : ∀ w : V, (L) w → ℂ) (Y : Finset I) : Prop :=
  ∃ (a : ∀ v : Y, SchwartzBruhat ((G) v.val)) (f : ∀ w : V, (L) w → ℂ) (t : KPTraceCentralTest Δ) (z : ℂ),
    (∀ v : Y, f (.inl v.val) = centerAverage (m (.inl v.val)) (ξ ω (.inl v.val)) (a v)) ∧
    (∀ v ∉ Y, f (.inl v) = F (.inl v)) ∧ (∀ v, f (.inr v) = F (.inr v)) ∧
    t.ω = ω ∧ t.μ = τ ∧ IsKPRestrictedTest J (ξ ω) f ∧ z ≠ 0 ∧
    HasKPTraceValue P t (kpSourceAction S hS) δ f z

variable {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ}

omit [MeasurableSpace (AdelicGL.determinantNormOne K (r+1))] in
/-- A matching central character acts on the source by the prescribed scalar. -/
theorem kpSourceAction.central (hχ : S.HasCentralCharacter χ) (z : Subgroup.center N) (x : X) :
    kpSourceAction S hS z.val x = (kpTraceCuspidalCharacter r χ z : ℂ) • x :=
  Subtype.ext (kpTraceLinearAction.central hχ z x.val x.property)

variable [BorelSpace (AdelicGL.determinantNormOne K (r+1))]

variable [SecondCountableTopology (AdelicGL.determinantNormOne K (r+1))]
  [LocallyCompactSpace (AdelicGL.determinantNormOne K (r+1))] [T2Space (AdelicGL.determinantNormOne K (r+1))]

/-- A nonzero trace of the uncut test on the source suffices. Central
averaging multiplies it by the nonzero volume of the cutoff. -/
theorem HasKPSourceDetection.of_uncut (hχ : S.HasCentralCharacter χ)
    {τ : Measure (Subgroup.center N)} [τ.IsHaarMeasure]
    (m : ∀ w : V, Measure (Subgroup.center ((L) w))) (F : ∀ w : V, (L) w → ℂ) (Y : Finset I)
    (a : ∀ v : Y, SchwartzBruhat ((G) v.val)) (f : ∀ w : V, (L) w → ℂ) (t : KPTraceCentralTest Δ)
    (hw : t.ω = kpTraceCuspidalCharacter r χ) (hm : t.μ = τ)
    (hon : ∀ v : Y, f (.inl v.val) = centerAverage (m (.inl v.val)) (ξ t.ω (.inl v.val)) (a v))
    (hout : ∀ v ∉ Y, f (.inl v) = F (.inl v)) (hinf : ∀ v, f (.inr v) = F (.inr v))
    (hf : IsKPRestrictedTest J (ξ t.ω) f) (hp : KPTraceCoverData.IsLinearProduct t.full f)
    {z : ℂ} (hz : z ≠ 0)
    (htr : HasKPBlockTrace (fun x => ∫ g, t.f g • kpSourceAction S hS g x ∂δ) z) :
    HasKPSourceDetection S hS (kpTraceCuspidalCharacter r χ) τ m F Y := by
  have : t.μ.IsHaarMeasure := hm.symm ▸ inferInstanceAs τ.IsHaarMeasure
  let := kpTraceNormOneRational_discrete K (r+1)
  let := discreteTopology_subgroupOf Δ (Subgroup.center N)
  obtain ⟨hδ,_⟩ := kpTraceLinearUnitary.haar (K := K) (r := r)
  obtain ⟨T,hT,ht,hval⟩ := htr.smul (t.cutScalar t.ω)
  refine ⟨a,f,t,_,hw ▸ hon,hout,hinf,hw,hm,hw ▸ hf,mul_ne_zero t.cutScalar_self_ne_zero hz,
    t,T,rfl,rfl,hp.quotient (Nat.succ_ne_zero r) t.continuous_char hf,?_,ht,hval⟩
  intro x
  refine (hT x).trans (t.integral_cut_smul δ (kpSourceAction.continuous S hS x) ?_).symm
  intro u g
  rw [map_mul,hw]
  exact kpSourceAction.central S hS hχ u _

/-- Choose a nonzero factor for every ordinary cut by evaluating the
indexed factorization at a detecting trace on the source. -/
theorem HasKPSourceDetection.exists_factor (e : ∀ v : I, FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion)
    (he : ∀ v, Continuous (e v)) (heK : ∀ v (x : K), e v (algebraMap K (FiniteCompletion K v) x) =
      algebraMap K (HeightOneSpectrum.adicAbv K v).Completion x)
    (ω : Subgroup.center N →* ℂˣ) (τ : Measure (Subgroup.center N)) [τ.IsHaarMeasure]
    (m : ∀ w : V, Measure (Subgroup.center ((L) w))) [∀ w, (m w).IsHaarMeasure]
    (F : ∀ w : V, (L) w → ℂ) (Y : Finset I) (μ : ∀ v : I, Measure ((G) v)) [∀ v, (μ v).IsHaarMeasure]
    {U : I → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]
    (π : ∀ v, Representation ℂ ((G) v) (U v)) (hπ : ∀ v, IsAdmissible (π v))
    (hi : ∀ v, (π v).IsIrreducible) (his : ∀ v, IsCuspidalRealizationLocalComponent S v
      ((π v).comp (Matrix.GeneralLinearGroup.map (e v).toRingHom)))
    (h : HasKPSourceDetection S hS ω τ m F Y) :
    ∃ c, c ≠ 0 ∧ HasKPSourceFactor S hS ω τ m F Y μ π hπ c := by
  obtain ⟨a₀,f,t,z,hon₀,hout,hinf,rfl,rfl,hf,hz,htr⟩ := h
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
  have heq := hc a₀ f z hon₀ (fun _ _ => rfl) htr
  refine ⟨c,fun h0 => hz (heq.trans (by rw [h0,mul_zero])),?_⟩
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

end Langlands.KazhdanPatterson
