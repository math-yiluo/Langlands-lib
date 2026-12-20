import Langlands.Covering.KazhdanPatterson.KPJointOrdinaryRoot
import Langlands.Covering.KazhdanPatterson.KPJointLinearTrace

/-! # A common ordinary presentation for all inserted words -/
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
open scoped NNReal
private local instance : MeasurableSpace ℝ≥0ˣ := borel _
private local instance : BorelSpace ℝ≥0ˣ := ⟨rfl⟩
variable [T2Space (AdelicGL K 2)]
    [SecondCountableTopology (AdelicGL.determinantNormOne K (1 + 1))]
    [LocallyCompactSpace (AdelicGL.determinantNormOne K (1 + 1))]
    [MeasurableSpace (AdelicGL.determinantNormOne K (1 + 1))]
    [BorelSpace (AdelicGL.determinantNormOne K (1 + 1))]
    (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure]
    (δ₀ : Measure (AdelicGL.determinantNormOne K (1 + 1))) [δ₀.IsHaarMeasure]
open KPTraceCoverData RankTwoMoments
attribute [local instance] trivialCoefficientAction
local notation "W" => {v : FinitePlace K // v ∉ V}
open scoped CompactlySupported
open AdelicBlockEisensteinGeometry
local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (1+1)) (CommRingCat.of K)
local notation "Z" => AdelicGroupPoints K GLG
local notation "M" => standardCompactPoints K (1 + 1)
local notation "Words" => List (W × ℕ × ℤ)

/-- Two ordinary test factors for the initial operator and a split-normalized
joint convolution for every word, with a single underlying test family. -/
def kpJointOrdinaryPresentation
    (ψ : (∀ v : NumberField.InfinitePlace K, GeneralLinear 2 (placeCompletion K (.inr v))) → ℂ)
    (g : ∀ v : FinitePlace K, GeneralLinear 2 (placeCompletion K (.inl v)) → ℂ)
    (z : ℂ) (T : H →L[ℂ] H) : Prop :=
  (∃ (p v : C_c(Z, ℂ)) (c : ℂ), IsAdelicTestFunction K GLG p ∧ LeftFixedAtInfinity M p ∧
    LeftFixedOutside V p ∧ IsAdelicTestFunction K GLG v ∧ LeftFixedAtInfinity M v ∧
    T = c • (ordinaryAction p * (ordinaryAction v).adjoint)) ∧
  ∀ l : Words,
    let k := kpJointFullLinearTest ψ (kpJointWordLinear (tameLetters l) g)
    ∃ (hk : Continuous k) (hs : HasCompactSupport k),
      ordinaryWordOperator V l * T = (jointMomentScale V l * z) • kpJointOrdinaryOperator α δ₀ hk hs

section Insertions
attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
  kpGlobalLiftRationalGroup kpGlobalLiftContinuousGroup kpGlobalLiftSmoothGroup
  kpGlobalLiftFormsGroup kpGlobalLiftStableGroup kpGlobalLiftOperatorGroup
local notation "Letter" => W × Fin 3 × Bool
open HarmonicAnalysis
attribute [local instance] CuspidalSpectralPresentation.associatedSpectrumLocalTopology
  CuspidalSpectralPresentation.associatedSpectrumLocalTopologicalGroup
  CuspidalSpectralPresentation.associatedSpectrumLocalMeasurableSpace
  CuspidalSpectralPresentation.associatedSpectrumLocalBorelSpace
local notation "G" v:max => FiniteLocalGL K 2 v
local notation "μ" v:max => sphericalHaar (padicField v) 1
private local instance (v : FinitePlace K) : (sphericalHaar (padicField v) 1).IsHaarMeasure :=
  sphericalHaar_isHaar (padicField v) 1
local notation "X" => fun w : Letter => G w.1.val
local notation "ν" => fun w : Letter => μ w.1.val
variable {hζ : (primitiveRoots n K).Nonempty} {C : KPTraceCoverData hζ 2 0}
    {u : ∀ v : FinitePlace K, (C.datum.localCocycle (.inl v)).Extension → ℂ}

omit [SecondCountableTopology (AdelicGL.determinantNormOne K (1 + 1))]
    [LocallyCompactSpace (AdelicGL.determinantNormOne K (1 + 1))]
    [MeasurableSpace (AdelicGL.determinantNormOne K (1 + 1))]
    [BorelSpace (AdelicGL.determinantNormOne K (1 + 1))] in
theorem kpJointFiniteData.linear_word_test
    {ψ : (∀ v : NumberField.InfinitePlace K, GeneralLinear 2 (placeCompletion K (.inr v))) → ℂ}
    {g : ∀ v : FinitePlace K, GeneralLinear 2 (placeCompletion K (.inl v)) → ℂ}
    (h : kpJointFiniteData C g u) (hk : Continuous (kpJointFullLinearTest ψ g))
    (hs : HasCompactSupport (kpJointFullLinearTest ψ g)) (l : List Letter) :
    Continuous (kpJointFullLinearTest ψ (kpJointWordLinear l g)) ∧
      HasCompactSupport (kpJointFullLinearTest ψ (kpJointWordLinear l g)) := by
  let j := fun (w : Letter) (x : (X) w) => adelicHomeomorph K 2 (kpLinearPlaceMap K 1 w.1.val x)
  have hj : ∀ w, Continuous (j w) := fun w => kpTraceLinearCoordinate.continuous w.1.val
  rw [h.linear_word]
  exact kpTraceInsertWord.test («X» := X) ν hj (fun w => (kpTraceLinearLetter (r := 1) w).continuous)
    (fun w => (kpTraceLinearLetter (r := 1) w).hasCompactSupport) hk hs l
end Insertions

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
private local instance : SecondCountableTopology (InfiniteAdelicGL K (1 + 1)) := infiniteGL_secondCountableTopology K 2
variable [MeasurableSpace (InfiniteAdelicGL K (1 + 1))] [BorelSpace (InfiniteAdelicGL K (1 + 1))]
    (β : Measure (InfiniteAdelicGL K (1 + 1))) [β.IsHaarMeasure]
    (φ : SmoothCompactKernel K (1 + 1))
local notation "a" => ((kpJointArchTest β φ).val.val ∘ (jointCoordinates K).symm)
local notation "F" => kpJointFiniteLinear V (fun v => f v)
local notation "B" => kpAmbientTest K 1 V b hb m β φ f
local notation "d" => kpJointLinearNormalization n V ν m hv β α δ₀
local notation "A" l:max => kpJointFullLinearTest a (kpJointWordLinear (tameLetters l) F)
variable {hζ : (primitiveRoots n K).Nonempty} {C : KPTraceCoverData hζ 2 0}
    {u : ∀ v : FinitePlace K, (C.datum.localCocycle (.inl v)).Extension → ℂ}
    [CompactSpace (AdeleQuotient K)]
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
theorem kpAmbientTest.presentation (h : kpJointFiniteData C F u) (hs : kpJointFiniteSchwartz C F u)
    (ht : kpJointFiniteUnits C F u) : kpJointOrdinaryPresentation V α δ₀ a F d B := by
  have hf := (ht.tensors h hs).1
  refine ⟨kpAmbientTest.two_tests n V hv f φ hf ν m b hb hbK β, fun l => ?_⟩
  have hc := initial_test V f β φ hf
  obtain ⟨hk,hK⟩ := h.linear_word_test n V hc.1 hc.2 (tameLetters l)
  refine ⟨hk,hK,?_⟩
  exact (kpAmbientTest.word_global n V ν m hv b hb hbK f β φ α δ₀ h hs ht l hk hK).trans
    (smul_smul (jointMomentScale V l) d (kpJointOrdinaryOperator α δ₀ hk hK))

end Langlands.KazhdanPatterson
