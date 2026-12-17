import Langlands.Covering.KazhdanPatterson.KPFixedCentreSourceDetection
import Langlands.Covering.KazhdanPatterson.KPFixedCentreNormalizedTrace

/-! # Detecting the ordinary coefficient before passing to the norm one group -/
set_option Elab.async false
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7500000
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory MeasureTheory.Measure Global Filter KTheory NumberField IsDedekindDomain
open NormalizedTwoCocycle.Extension (inl projection)
open scoped Classical
attribute [local instance] trivialCoefficientAction
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
set_option quotPrecheck false
local notation "V" => KTheory.NumberFieldPlace K
local notation "L" => fun w => GeneralLinear (r+1) (KTheory.placeCompletion K w)
local notation "D" => C.datum
local notation "B" => fun w => NormalizedTwoCocycle.Extension ((D).localCocycle w)
open GeneralLinear GlobalClassFieldTheory.Reciprocity Automorphic
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
set_option maxRecDepth 8192
local notation "Z" => Subgroup.center (D).cocycle.Extension
open TraceFormula AdelicBlockDeterminantCharacter kpTraceCentreCoordinates
open scoped NNReal
private local instance splitMeasurable : MeasurableSpace ℝ≥0ˣ := borel _
local notation "H" => AdelicGL.determinantNormOne K (r+1)
local notation "M" => (D).cocycle.Extension ⧸ kpSplitCentreLift D
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "ω" => fun χ => kpTraceLinearCharacter (Nat.succ_pos r) (centralIdeleCharacter K χ).toMonoidHom
open BaseChange JacquetLanglands
local notation "Δ" => adelicDeterminantNormOneRational K (r+1)
open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Analysis Langlands.Analysis.OperatorIdeals
open GroupSchemeFunctions DiscreteHeckeIsolation
open scoped _root_.CategoryTheory.MonObj
attribute [local instance] kpGlobalLiftRationalGroup kpGlobalLiftContinuousGroup kpGlobalLiftSmoothGroup
  kpGlobalLiftFormsGroup kpGlobalLiftStableGroup kpGlobalLiftOperatorGroup

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)
private local instance : BorelSpace ℝ≥0ˣ := ⟨rfl⟩
open GeneralLinearGroupPoints
local notation "μG₀" => Measure.map (normOneAdelicHomeomorph K (r+1))
  (Measure.haar : Measure (normOneSubgroup K GLG))
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology
private local instance : IsTopologicalGroup C.datum.cocycle.Extension :=
  C.datum.adelic_isTopologicalGroup C.levels

variable [CompactSpace (AdeleQuotient K)]
  [MeasurableSpace (AdelicGL.determinantNormOne K (r+1))]
  [MeasurableSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
  {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} {Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ}
private local instance (S : CuspidalOperatorRealization K r) :
    CompleteSpace (cuspidalRealizationClosure K r S) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe
local notation "χ'" => fun χ => kpTraceLinearRestriction (Nat.succ_ne_zero r) ((ω) χ)
private local instance (w : KTheory.NumberFieldPlace K) :
    MeasurableSpace (GeneralLinear (r+1) (KTheory.placeCompletion K w)) := borel _
private local instance (w : KTheory.NumberFieldPlace K) :
    BorelSpace (GeneralLinear (r+1) (KTheory.placeCompletion K w)) := ⟨rfl⟩
local notation "G" => fun v => GeneralLinear (r+1) (HeightOneSpectrum.adicAbv K v).Completion
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace
open HarmonicAnalysis HarmonicAnalysis.Distribution
local notation "P" => Global.FinitePlace K

local notation "l₀" => fun w : V => kpTraceLinearTailUnit (r := r+1) w
local notation "Ag" => AdelicGL K (r+1)
local notation "e" => adelicHomeomorph K (r+1)
local notation "e₀" => ContinuousMulEquiv.symm (kpTraceNormSplit (K := K) (Nat.succ_ne_zero r))
local notation "q₀" => kpTraceLinearQuotient (K := K) (Nat.succ_ne_zero r)
local notation "Q" => kpNumberFieldAdelicLinearHomeomorph (K := K) n (r+1)

/-- Ordinary finite tests on `Y`, spherical units elsewhere at finite places,
and the prescribed factors at infinity. -/
def kpSourceFamily (fArch : ∀ w : V, (L) w → ℂ) (Y : Finset P)
    (a : ∀ v : Y, SchwartzBruhat ((G) v.val)) : ∀ w : V, (L) w → ℂ := fun w => match w with
  | .inl v => if hv : v ∈ Y then (a ⟨v,hv⟩).val else (l₀) (.inl v)
  | .inr v => fArch (.inr v)

variable {R : CuspidalOperatorRealization K r} {hR : CuspidalPairPoles.IsTrivialOnSplitCentre R}
  {J : Type} [Group J] [TopologicalSpace J] [IsTopologicalGroup J] [MeasurableSpace J] [BorelSpace J]
  {β : J →* AdelicGL K (r+1)} {μJ : Measure J} {Y : Finset (Global.FinitePlace K)}
  {fArch : ∀ w, GeneralLinear (r+1) (KTheory.placeCompletion K w) → ℂ}

omit [CompactSpace (AdeleQuotient K)] [MeasurableSpace (AdelicGL.determinantNormOne K (r+1))] in
theorem kpSourceFamily_on (fArch : ∀ w : V, (L) w → ℂ)
    (a : ∀ v : Y, SchwartzBruhat ((G) v.val)) (v : P) (hv : v ∈ Y) :
    kpSourceFamily fArch Y a (.inl v) = (a ⟨v,hv⟩).val := by
  simp only [kpSourceFamily]
  exact dite_eq_left hv

omit [CompactSpace (AdeleQuotient K)] [MeasurableSpace (AdelicGL.determinantNormOne K (r+1))] in
theorem kpSourceFamily_off (fArch : ∀ w : V, (L) w → ℂ)
    (a : ∀ v : Y, SchwartzBruhat ((G) v.val)) (v : P) (hv : v ∉ Y) :
    kpSourceFamily fArch Y a (.inl v) = (l₀) (.inl v) := by
  simp only [kpSourceFamily]
  exact dite_eq_right hv

/-- A nonzero trace on the source for a full adelic tensor, computed in
coordinates `β`. The integrand uses the original action of the full group. -/
def HasKPAdelicSourceTrace (n : ℕ) [NeZero n] (R : CuspidalOperatorRealization K r)
    (hR : CuspidalPairPoles.IsTrivialOnSplitCentre R) (β : J →* Ag) (μJ : Measure J)
    (fArch : ∀ w : V, (L) w → ℂ) (Y : Finset P) : Prop :=
  ∃ (a : ∀ v : Y, SchwartzBruhat ((G) v.val)) (z : ℂ),
    let k := linearTensor (kpNumberFieldAdelicLinearHomeomorph (K := K) n (r+1)) (kpSourceFamily fArch Y a)
    (∀ g, g ∉ β.range → k g = 0) ∧ z ≠ 0 ∧
      HasKPBlockTrace (fun x => ∫ y, k (β y) • kpLinearClosureAction R hR ((e).symm (β y)) x ∂μJ) z

omit [MeasurableSpace (AdelicGL.determinantNormOne K (r+1))] [TopologicalSpace J]
  [IsTopologicalGroup J] [BorelSpace J] in
/-- Enlarging the selected set preserves the same tensor and trace. -/
theorem HasKPAdelicSourceTrace.mono (h : HasKPAdelicSourceTrace n R hR β μJ fArch Y)
    {Y' : Finset P} (hle : Y ⊆ Y') : HasKPAdelicSourceTrace n R hR β μJ fArch Y' := by
  obtain ⟨a,z,ha⟩ := h
  let b (v : Y') : SchwartzBruhat ((G) v.val) := if hv : v.val ∈ Y then a ⟨v.val,hv⟩
    else ⟨_,kpTraceLinearTailUnit_test v.val⟩
  have he : kpSourceFamily fArch Y' b = kpSourceFamily fArch Y a := by
    funext w
    cases w with
    | inr v => rfl
    | inl v =>
      by_cases hv : v ∈ Y
      · rw [kpSourceFamily_on _ _ v (hle hv),kpSourceFamily_on _ _ v hv]
        simp only [b,dite_eq_left hv]
        rfl
      by_cases hv' : v ∈ Y'
      · rw [kpSourceFamily_on _ _ v hv',kpSourceFamily_off _ _ v hv]
        simp only [b,dite_eq_right hv]
      rw [kpSourceFamily_off _ _ v hv',kpSourceFamily_off _ _ v hv]
  refine ⟨b,z,?_⟩
  rw [he]
  exact ha

namespace KPTraceCoverData

omit [CompactSpace (AdeleQuotient K)] [MeasurableSpace (AdelicGL.determinantNormOne K (r+1))]
  [MeasurableSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)] in
private theorem exists_source_pair
    (hinf : ∀ v : NumberField.InfinitePlace K,
      Continuous (fArch (.inr v)) ∧ HasCompactSupport (fArch (.inr v)))
    (a : ∀ v : Y, SchwartzBruhat ((G) v.val)) :
    ∃ u, kpTraceTensorFactors D C.ε.val (kpSourceFamily fArch Y a) u := by
  obtain ⟨_,u,hu,_⟩ := C.exists_tame_tensor
  have h (w : V) : Continuous (kpSourceFamily fArch Y a w) ∧ HasCompactSupport (kpSourceFamily fArch Y a w) := by
    cases w with
    | inr v => exact hinf v
    | inl v =>
      by_cases hv : v ∈ Y
      · rw [kpSourceFamily_on _ _ v hv]
        exact ⟨(a ⟨v,hv⟩).property.1.continuous,(a ⟨v,hv⟩).property.2⟩
      rw [kpSourceFamily_off _ _ v hv]
      obtain ⟨hc,hk⟩ := kpTraceLinearTailUnit_test (r := r+1) v
      exact ⟨hc.continuous,hk⟩
  refine ⟨u,fun w => (h w).1,fun w => (h w).2,?_,hu.2.2.2⟩
  have hfin : (Sum.inl '' (Y : Set P) ∪ Set.range Sum.inr : Set V).Finite :=
    (Y.finite_toSet.image _).union (Set.finite_range _)
  filter_upwards [hfin.compl_mem_cofinite,eventually_adelicTameLinearLevel_eq (K := K) n (r+1)] with w hw hJ g
  rw [hJ]
  cases w with
  | inr v => exact (hw (Or.inr ⟨v,rfl⟩)).elim
  | inl v =>
    have hv : v ∉ Y := fun hv => hw (Or.inl ⟨v,hv,rfl⟩)
    rw [kpSourceFamily_off _ _ v hv]
    rfl

variable [BorelSpace (AdelicGL.determinantNormOne K (r+1))]

/-- A single detecting tensor on the full adelic group works for every
sufficiently large set of places, with the same averaged complement. -/
theorem RealizesRestrictedTensor.eventually_sourceDetection
    [∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    [∀ w : V, BorelSpace (Subgroup.center (B w))]
    {α : Measure ℝ≥0ˣ} {σ₀ : Measure (Subgroup.center H)} {τ : Measure (Subgroup.center M)}
    {m : ∀ w : V, Measure (Subgroup.center ((L) w))} {p : ∀ w : V, Measure (Subgroup.center (B w))}
    [∀ w, (m w).IsHaarMeasure] [∀ w, (p w).IsHaarMeasure]
    {b t : ℂ} {ψ : Subgroup.center M →* ℂˣ}
    (h : C.RealizesRestrictedTensor α σ₀ τ m p b t χ Ω ψ)
    [α.IsHaarMeasure] [σ₀.IsHaarMeasure] (hb : b ≠ 0) (hχ : R.HasCentralCharacter χ)
    [μJ.IsHaarMeasure] (hβ : Continuous β) (ho : IsOpenMap β) (hk : (β.ker : Set J).Finite)
    (hinf : ∀ v : NumberField.InfinitePlace K,
      Continuous (fArch (.inr v)) ∧ HasCompactSupport (fArch (.inr v)))
    (hdet : HasKPAdelicSourceTrace n R hR β μJ fArch Y) :
    ∀ᶠ Y' : Finset P in atTop, HasKPSourceDetection R hR ((ω) χ) σ₀ m
      (kpTensorCentralAverages m ((χ') χ) (fun w => match w with
        | .inl v => (l₀) (.inl v)
        | .inr v => fArch (.inr v))) Y' := by
  filter_upwards [eventually_ge_atTop Y] with Y' hY
  obtain ⟨a,z,hout,hz,htr⟩ := hdet.mono hY
  let f := kpSourceFamily fArch Y' a
  obtain ⟨u,hfac⟩ := C.exists_source_pair hinf a
  have hr := h.restrictedAverages C f u hfac
  unfold RealizesRestrictedTensor at h
  obtain ⟨_,_,_,_,_,hp⟩ := h.2.2.2.2.2 f u hfac
  have hl := (hr.products C hp).1
  obtain ⟨hc,ht⟩ := (h.rational C).1
  obtain ⟨s,hsμ,hsω,_,_⟩ := exists_kpTraceLinearProduct (Nat.succ_ne_zero r) ((ω) χ) hc ht hr.1 σ₀
  have : s.μ.IsHaarMeasure := hsμ.symm ▸ inferInstanceAs σ₀.IsHaarMeasure
  let := kpTraceNormOneRational_discrete K (r+1)
  let := discreteTopology_subgroupOf Δ (Subgroup.center H)
  obtain ⟨htL,_,_,_,_,_,h₂,hsc,hlc,hlc₀,_⟩ := C.tensorTopology (Nat.succ_ne_zero r)
  let : SecondCountableTopology H := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : T2Space H := Topology.IsEmbedding.subtypeVal.t2Space
  let : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
  let : MeasurableSpace Ag := borel _
  have : BorelSpace Ag := ⟨rfl⟩
  obtain ⟨hδ,_⟩ := kpTraceLinearUnitary.haar (K := K) (r := r)
  obtain ⟨d,hd,hscale⟩ := exists_kpNormalizedTraceScale e₀ α μG₀ β μJ s q₀ hβ ho hk b hb
  obtain ⟨hcont,hcomp⟩ := kpTrace_linearTensor_test n hfac.1 hfac.2.1 hfac.2.2.1
  refine ⟨a,kpTensorCentralAverages m ((χ') χ) f,s,d * z,?_,?_,fun _ => rfl,hsω,hsμ,hr.1,
    mul_ne_zero hd hz,hscale (kpSourceAction R hR) (kpSourceAction.continuous R hR) ?_
      (linearTensor Q f) hcont hcomp hout _ ?_ z ?_⟩
  · intro v
    apply congrArg (centerAverage (m (.inl v.val)) ((χ') χ (.inl v.val)))
    exact kpSourceFamily_on fArch a v.val v.property
  · intro v hv
    apply congrArg (centerAverage (m (.inl v)) ((χ') χ (.inl v)))
    exact kpSourceFamily_off fArch a v hv
  · intro u x
    rw [hsω]
    exact kpSourceAction.central R hR hχ u x
  · rw [hsμ,hsω]
    exact hl.quotient (Nat.succ_ne_zero r) hc hr.1
  · have he (g : Ag) (x : cuspidalRealizationClosure K r R) :
        kpSourceAction R hR ((e₀) g).2 x = kpLinearClosureAction R hR ((e).symm g) x :=
      Subtype.ext (kpTraceLinearAction.split g x.val)
    simp_rw [he]
    exact htr

end KPTraceCoverData
end Langlands.KazhdanPatterson
