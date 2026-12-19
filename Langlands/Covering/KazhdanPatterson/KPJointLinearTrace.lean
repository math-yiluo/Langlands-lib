import Langlands.Covering.KazhdanPatterson.KPJointLinearSelected
import Langlands.Covering.KazhdanPatterson.KPJointLinearTame
import Langlands.Covering.KazhdanPatterson.KPRankTwoOrdinaryAction

/-! # Ordinary discrete trace after word insertion -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 650000
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Global Automorphic CompletionPadic Langlands.Unramified
open Langlands.BaseChange Langlands.Correspondence Langlands.TraceFormula
variable {K : Type} [Field K] [NumberField K]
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

open KPSphericalCuspidalFamily Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000
set_option quotPrecheck false
local notation "H" => CanonicalL2 K 1
open GeneralLinearGroupPoints ArchimedeanGL ArchimedeanUnitary KPArchRadial RestrictedTensor
open KTheory GlobalClassFieldTheory.Reciprocity IsDedekindDomain Langlands.ClassFieldTheory.Global.Artin
open NumberField hiding FinitePlace InfinitePlace
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
variable (n : ℕ) [NeZero n] (V : Finset (FinitePlace K))
open Langlands.HarmonicAnalysis _root_.MeasureTheory.Measure
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
local notation "Y" => FiniteAdelicGL K 2
private local instance : T2Space Y := finiteAdelicGL_t2Space K 2
private local instance : SecondCountableTopology Y :=
  (finiteHomeomorph K 2).symm.toHomeomorph.secondCountableTopology

variable [MeasurableSpace (FiniteAdelicGL K 2)] [BorelSpace (FiniteAdelicGL K 2)]
    (ν : Measure (FiniteAdelicGL K 2)) [ν.IsHaarMeasure]
    [∀ w : V, MeasurableSpace (GeneralLinear 2 (HeightOneSpectrum.adicAbv K w.val).Completion)]
    [∀ w : V, BorelSpace (GeneralLinear 2 (HeightOneSpectrum.adicAbv K w.val).Completion)]
    (m : ∀ w : V, Measure (GeneralLinear 2 (HeightOneSpectrum.adicAbv K w.val).Completion))
    [∀ w, (m w).IsHaarMeasure]
    (hv : ∀ w : {v : FinitePlace K // v ∉ V},
        (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)
variable (b : ∀ w : FinitePlace K, FiniteCompletion K w ≃+* (HeightOneSpectrum.adicAbv K w).Completion)
    (hb : ∀ w, Continuous (b w) ∧ Continuous (b w).symm)
    (hbK : ∀ w (x : K), b w (algebraMap K _ x) = algebraMap K _ x)
    (f : ∀ v : V, SchwartzBruhat (GeneralLinear 2 (HeightOneSpectrum.adicAbv K v.val).Completion))
open scoped NNReal
private local instance : MeasurableSpace ℝ≥0ˣ := borel _
private local instance : BorelSpace ℝ≥0ˣ := ⟨rfl⟩
private local instance : SecondCountableTopology (InfiniteAdelicGL K (1 + 1)) := infiniteGL_secondCountableTopology K 2
variable [MeasurableSpace (InfiniteAdelicGL K (1 + 1))] [BorelSpace (InfiniteAdelicGL K (1 + 1))]
    (β : Measure (InfiniteAdelicGL K (1 + 1))) [β.IsHaarMeasure]
    (φ : SmoothCompactKernel K (1 + 1))
local notation "a" => ((kpJointArchTest β φ).val.val ∘ (jointCoordinates K).symm)
variable [T2Space (AdelicGL K 2)]
    [SecondCountableTopology (AdelicGL.determinantNormOne K (1 + 1))]
    [LocallyCompactSpace (AdelicGL.determinantNormOne K (1 + 1))]
    [MeasurableSpace (AdelicGL.determinantNormOne K (1 + 1))]
    [BorelSpace (AdelicGL.determinantNormOne K (1 + 1))]
    (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure]
    (δ₀ : Measure (AdelicGL.determinantNormOne K (1 + 1))) [δ₀.IsHaarMeasure]
local notation "F" => kpJointFiniteLinear V (fun v => f v)
open KPTraceCoverData RankTwoMoments
attribute [local instance] trivialCoefficientAction
local notation "W" => {v : FinitePlace K // v ∉ V}
local notation "B" => kpAmbientTest K 1 V b hb m β φ f
local notation "d" => kpJointLinearNormalization n V ν m hv β α δ₀
local notation "A" l:max => kpJointFullLinearTest a (kpJointWordLinear (tameLetters l) F)

section Source
variable {ψ : (∀ v : NumberField.InfinitePlace K, GeneralLinear 2 (placeCompletion K (.inr v))) → ℂ}
    {g : ∀ v : FinitePlace K, GeneralLinear 2 (placeCompletion K (.inl v)) → ℂ}
    (hk : Continuous (kpJointFullLinearTest ψ g)) (hK : HasCompactSupport (kpJointFullLinearTest ψ g))

/-- The split-normalized convolution in the `CanonicalL2` notation of the ordinary spectrum. -/
def kpJointOrdinaryOperator : H →L[ℂ] H := kpJointLinearOperator α δ₀ hk hK

/-- Ordinary discrete trace of the split-normalized convolution. -/
def kpJointOrdinaryTrace : ℂ :=
  operatorTrace (ordinaryDiscrete (K := K) (kpJointOrdinaryOperator α δ₀ hk hK))
end Source

variable {hζ : (primitiveRoots n K).Nonempty} {C : KPTraceCoverData hζ 2 0}
    {u : ∀ v : FinitePlace K, (C.datum.localCocycle (.inl v)).Extension → ℂ}
    [CompactSpace (AdeleQuotient K)]

omit [MeasurableSpace Y] [BorelSpace Y]
    [∀ w : V, MeasurableSpace (GeneralLinear 2 (HeightOneSpectrum.adicAbv K w.val).Completion)]
    [∀ w : V, BorelSpace (GeneralLinear 2 (HeightOneSpectrum.adicAbv K w.val).Completion)]
    [CompactSpace (AdeleQuotient K)] in
private theorem inserted (h : kpJointFiniteData C F u) (l : List (W × ℕ × ℤ))
    (ht : Continuous (kpJointFullLinearTest a F)) (hT : HasCompactSupport (kpJointFullLinearTest a F))
    (hk : Continuous (A l)) (hK : HasCompactSupport (A l)) (x : H) :
    kpTraceAmbientWord (r := 1) (tameLetters l) (kpJointOrdinaryOperator α δ₀ ht hT x) =
      kpJointOrdinaryOperator α δ₀ hk hK x := by
  exact (h.linear_integral α δ₀ ht hT (tameLetters l) x).symm.trans
    (kpJointLinearOperator.apply α δ₀ hk hK x).symm

omit [MeasurableSpace Y] [BorelSpace Y]
    [∀ w : V, MeasurableSpace (GeneralLinear 2 (HeightOneSpectrum.adicAbv K w.val).Completion)]
    [∀ w : V, BorelSpace (GeneralLinear 2 (HeightOneSpectrum.adicAbv K w.val).Completion)]
    [SecondCountableTopology (AdelicGL.determinantNormOne K (1 + 1))]
    [LocallyCompactSpace (AdelicGL.determinantNormOne K (1 + 1))]
    [MeasurableSpace (AdelicGL.determinantNormOne K (1 + 1))]
    [BorelSpace (AdelicGL.determinantNormOne K (1 + 1))]
    [CompactSpace (AdeleQuotient K)] in
private theorem initial_test (hf : IsLocallyConstant (finiteLinearTensor F) ∧ HasCompactSupport (finiteLinearTensor F)) :
    Continuous (kpJointFullLinearTest a F) ∧ HasCompactSupport (kpJointFullLinearTest a F) := by
  have ha : Continuous a := (ArchimedeanGL.continuous K 2 (kpJointArchTest β φ)).comp
    (jointCoordinates K).symm.continuous
  have ha' : HasCompactSupport a := (kpJointArchTest β φ).property.comp_homeomorph
    (jointCoordinates K).symm.toHomeomorph
  exact (kpJointFullLinearTest.factors a F).test (ha.comp (jointCoordinates K).continuous)
    (ha'.comp_homeomorph (jointCoordinates K).toHomeomorph) hf.1.continuous hf.2

include hbK in
private theorem selected_scaled (hf : IsLocallyConstant (finiteLinearTensor F) ∧ HasCompactSupport (finiteLinearTensor F))
    (hc : Continuous (kpJointFullLinearTest a F) ∧ HasCompactSupport (kpJointFullLinearTest a F)) (x : H) :
    B x = d • kpJointOrdinaryOperator α δ₀ hc.1 hc.2 x :=
  kpAmbientTest.selected n V ν m hv b hb hbK f β φ α δ₀ hf.1.continuous hf.2 hc.1 hc.2 x

private theorem scale_word {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (X B₀ Y₀ T S : E →L[ℂ] E) (r z : ℂ) (h : ∀ x, B₀ x = z • T x) (k : ∀ x, Y₀ (T x) = S x)
    (hw : X * B₀ = r • (Y₀ * B₀)) : X * B₀ = r • (z • S) := by
  rw [hw]
  apply congrArg (fun y : E →L[ℂ] E => r • y)
  apply ContinuousLinearMap.ext
  intro x
  rw [mul_apply_eq_comp, h, map_smul, k, _root_.smul_apply]

set_option maxHeartbeats 4200000 in
include hbK in
theorem kpAmbientTest.word_global (h : kpJointFiniteData C F u) (hs : kpJointFiniteSchwartz C F u)
    (ht : kpJointFiniteUnits C F u) (l : List (W × ℕ × ℤ))
    (hk : Continuous (A l)) (hK : HasCompactSupport (A l)) :
    ordinaryWordOperator V l * B = jointMomentScale V l • (d • kpJointOrdinaryOperator α δ₀ hk hK) := by
  have hf := (ht.tensors h hs).1
  have hc := initial_test V f β φ hf
  have h1 := selected_scaled n V ν m hv b hb hbK f β φ α δ₀ hf hc
  have h2 := inserted n V f β φ α δ₀ h l hc.1 hc.2 hk hK
  have h3 := ordinaryWordOperator.letters V B (kpAmbientTest_outside K 1 V b hb m β φ f) l
  have h4 := scale_word (E := ↥H) (ordinaryWordOperator V l) B (kpTraceAmbientWord (r := 1) (tameLetters l))
    (kpJointOrdinaryOperator α δ₀ hc.1 hc.2) (kpJointOrdinaryOperator α δ₀ hk hK) (jointMomentScale V l) d h1 h2 h3
  exact h4

private theorem discrete_scale {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (Q : Submodule ℂ E) [CompleteSpace Q] (X : E →L[ℂ] E) (r z : ℂ) :
    operatorTrace (Q.orthogonalProjectionOnto ∘L (r • (z • X)) ∘L Q.subtypeL) =
      r * (z * operatorTrace (Q.orthogonalProjectionOnto ∘L X ∘L Q.subtypeL)) := by
  simp only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, operatorTrace_smul_any]

include hbK in
theorem kpAmbientTest.trace_global (h : kpJointFiniteData C F u) (hs : kpJointFiniteSchwartz C F u)
    (ht : kpJointFiniteUnits C F u) (l : List (W × ℕ × ℤ))
    (hk : Continuous (A l)) (hK : HasCompactSupport (A l)) :
    operatorTrace (ordinaryDiscrete (K := K) (ordinaryWordOperator V l * B)) =
      jointMomentScale V l * (d * kpJointOrdinaryTrace α δ₀ hk hK) := by
  rw [kpAmbientTest.word_global n V ν m hv b hb hbK f β φ α δ₀ h hs ht l hk hK]
  unfold kpJointOrdinaryTrace
  rw [traceDisc, traceDisc]
  exact discrete_scale (discreteSpectrum K (GroupScheme.GeneralLinear.groupScheme (Fin (1 + 1)) (CommRingCat.of K))
      (isConnectedReductive_generalLinear K (Fin (1 + 1)))) (kpJointOrdinaryOperator α δ₀ hk hK) (jointMomentScale V l) d

end Langlands.KazhdanPatterson
