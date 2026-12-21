import Langlands.Covering.KazhdanPatterson.KPOrdinaryWordConvolutionStatement
import Langlands.Covering.KazhdanPatterson.KPLabelConvolutionWordProof
import Langlands.Covering.KazhdanPatterson.KPTracePowerCoordinate

/-! # Full Haar formula for an ordinary outside word -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 320000
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Classical

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Automorphic Langlands.TraceFormula Langlands.HarmonicAnalysis
open DiscreteHeckeIsolation GeneralLinearLocalChart ArchimedeanGL GroupSchemeFunctions
open GeneralLinearGroupPoints NumberField IsDedekindDomain CompletionPadic
open Langlands.ClassFieldTheory.Global.Artin

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)


open RankTwoMoments KPArchRadial KPTraceCoverData GlobalClassFieldTheory.Reciprocity
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
  LocalFieldTopology.generalLinear_t2Space LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
private local instance (K : Type) [Field K] [NumberField K] (v : Global.FinitePlace K) :
    TotallyDisconnectedSpace (PlaceGroupPoints K
      (GroupScheme.GeneralLinear.groupScheme (Fin (1 + 1)) (CommRingCat.of K)) (.inr v)) :=
  GeneralLinearLocalChart.totallyDisconnectedSpace K 1 v

open kpTraceCentreCoordinates KTheory KPSphericalCuspidalFamily
open Langlands.Unramified Langlands.BaseChange Langlands.Correspondence Langlands.Global.RestrictionSplitCentre
open private scaled_restricted_product from Langlands.Covering.KazhdanPatterson.KPTraceLinearCoordinates
open private arch_invariant from Langlands.Covering.KazhdanPatterson.KPJointLinearInsertion
open private wordIntegral from Langlands.Covering.KazhdanPatterson.KPLabelConvolutionWordProof
set_option quotPrecheck false

section Test
variable {K : Type} [Field K] [NumberField K] (V : Finset (Global.FinitePlace K))
  (g : SmoothCompactKernel K 2)
  (f : ∀ v : V, SchwartzBruhat (GeneralLinear 2 (HeightOneSpectrum.adicAbv K v.val).Completion))
local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of K)
local notation "e" => adelicHomeomorph K 2
local notation "Q" => kpNumberFieldAdelicLinearHomeomorph (K := K) 1 2
local notation "t" => kpJointFiniteLinear V (fun v => f v)
local notation "F" => kpLinearCompletionTests (r := 1) kpTraceCompletion kpTraceCompletion.continuous V f
local notation "a" => g.val.val ∘ (jointCoordinates K).symm

private theorem initialTest : kpLinearRestrictedTest V g F = kpJointFullLinearTest a t ∘ (e) := by
  rw [kpJointFullLinearTest.tensor 1]
  funext x
  let z := (Q).symm ((e) x)
  let b := fun v => (F) v (atPlace K GLG (.inr v) x)
  let P := fun v => atPlace K GLG (.inr v) x ∈ integralOpenSubgroup K 1 v
  let A := fun w => kpJointLinearWeights t w (z w)
  have hi (v) (hv : v ∈ V) : A (.inl v) = (1 : ℂ) * b v := by
    simp only [A, kpJointLinearWeights, kpJointFiniteLinear, dite_eq_left hv, z,
      kpNumberFieldAdelicLinearHomeomorph_symm_apply, kpTraceCompletion.finite,
      b, kpLinearCompletionTests, one_mul]
    rfl
  have ho (v) (hv : v ∉ V) : A (.inl v) = (1 : ℂ) * (if P v then 1 else 0) := by
    simp only [A, kpJointLinearWeights, kpJointFiniteLinear, dite_eq_right hv, z,
      kpNumberFieldAdelicLinearHomeomorph_symm_apply, kpTraceCompletion.finite,
      kpTraceLinearTailUnit, one_mul]
    exact congrArg (fun p : Prop => if p then (1 : ℂ) else 0) (propext (kpTraceCompletion.integral v _))
  have hi' : (∏ w : NumberField.InfinitePlace K, A (.inr w)) = 1 :=
    Finset.prod_eq_one fun _ _ => rfl
  have hArch : (fun v => kpAdelicGLEval 2 (.inr v) ((e) x)) =
      jointCoordinates K (infiniteHomeomorph K 2 (AdelicGroupPoints.infinite K GLG x)) := by
    funext v
    rw [kpTraceCompletion.infinite]
    exact Units.ext (Matrix.ext fun _ _ => rfl)
  change _ = (∏ᶠ w, A w) * g.val.val ((jointCoordinates K).symm (fun v => kpAdelicGLEval 2 (.inr v) ((e) x)))
  rw [scaled_restricted_product V (fun _ => 1) b P A (Eventually.of_forall fun _ => rfl)
    (eventually_mem_integralOpenSubgroup K 1 x) hi ho, hi', finprod_one, one_mul, one_mul, hArch,
    ContinuousMulEquiv.symm_apply_apply, kpLinearRestrictedTest, restrictedAdelicTest, Set.indicator_apply]
  rw [ite_mul, zero_mul, mul_comm (∏ v ∈ V, b v)]
  rfl

attribute [local instance] CuspidalSpectralPresentation.associatedSpectrumLocalTopology
  CuspidalSpectralPresentation.associatedSpectrumLocalTopologicalGroup
  CuspidalSpectralPresentation.associatedSpectrumLocalMeasurableSpace
  CuspidalSpectralPresentation.associatedSpectrumLocalBorelSpace
local notation "Letter" => {v // v ∉ V} × Fin 3 × Bool
local notation "X" => fun s : Letter => FiniteLocalGL K 2 s.1.val
local notation "ν" => fun s : Letter => sphericalHaar (padicField s.1.val) 1
local notation "i" => fun s : Letter => (Sum.inl s.1.val : KTheory.NumberFieldPlace K)
local notation "p" => fun s : Letter => kpTraceLinearCoordinate (r := 1) s.1.val
local notation "d" => fun s : Letter => ⇑(kpTraceLinearLetter (r := 1) s)
local notation "j" => fun s : Letter => ⇑(kpLinearPlaceMap K 1 s.1.val)
local notation "J" => adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
  (kpNumberFieldTamePlaces (K := K) 1) 2

private theorem insertedTest (l : List Letter) :
    kpJointFullLinearTest a (kpJointWordLinear l t) ∘ (e) =
      kpTraceInsertWord («X» := X) ν j d l (kpLinearRestrictedTest V g F) := by
  have h : ∀ᶠ w : KTheory.NumberFieldPlace K in cofinite, ∀ y ∈ (J) w,
      kpJointLinearWeights t w y = 1 := by
    filter_upwards [(V.finite_toSet.image (Sum.inl : Global.FinitePlace K → KTheory.NumberFieldPlace K)).compl_mem_cofinite,
      eventually_adelicTameLinearLevel_eq (K := K) 1 2] with w hw hl y hy
    rw [hl] at hy
    cases w with
    | inl v =>
      have hv : v ∉ V := fun ht => hw ⟨_,ht,rfl⟩
      rw [kpJointLinearWeights, kpJointFiniteLinear, dite_eq_right hv, kpTraceLinearTailUnit, ite_eq_left hy]
    | inr => rfl
  have hh : kpJointFullLinearTest a (kpJointWordLinear l t) =
      kpTraceInsertWord («X» := X) ν (fun s => (e) ∘ (j) s) d l (kpJointFullLinearTest a t) := by
    rw [kpJointFullLinearTest.tensor 1, kpJointFullLinearTest.tensor 1, kpJointLinearWeights.word,
      kpTraceLinearInsert, kpTraceInsertWordAt.linear ν i p d Q h,
      show (fun s y => Q (RestrictedProduct.mulSingle J ((i) s) ((p) s y))) =
        (fun s => (e) ∘ (j) s) from funext fun s => funext fun y => kpTraceLinearCoordinate.single 1 s.1.val y]
    exact (kpTraceInsertWord.mul_invariant («X» := X) ν (fun s => (e) ∘ (j) s) d l _ _ (arch_invariant a)).symm
  rw [hh, initialTest V g f]
  exact kpTraceInsertWord.comp_hom («X» := X) ν (e).toMonoidHom j d l _
end Test

section Action
attribute [local instance] CuspidalSpectralPresentation.associatedSpectrumLocalTopology
  CuspidalSpectralPresentation.associatedSpectrumLocalTopologicalGroup
  CuspidalSpectralPresentation.associatedSpectrumLocalMeasurableSpace
  CuspidalSpectralPresentation.associatedSpectrumLocalBorelSpace
variable {K : Type} [Field K] [NumberField K]
local notation "G" v:max => FiniteLocalGL K 2 v
local notation "μ" v:max => sphericalHaar (padicField v) 1

private local instance (v : Global.FinitePlace K) : SecondCountableTopology (G v) :=
  (padicField v).canonicalTopologicalData.generalLinearSecondCountableTopology 2
private local instance (v : Global.FinitePlace K) : T2Space (G v) :=
  (padicField v).canonicalTopologicalData.generalLinearT2Space 2
private local instance (v : Global.FinitePlace K) : LocallyCompactSpace (G v) :=
  (padicField v).canonicalTopologicalData.generalLinearLocallyCompactSpace 2
private local instance (v : Global.FinitePlace K) : (sphericalHaar (padicField v) 1).IsHaarMeasure :=
  sphericalHaar_isHaar (padicField v) 1

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of K)

set_option maxHeartbeats 9500000 in
private theorem ordinaryIntegral (V : Finset (Global.FinitePlace K))
    (k : AdelicGroupPoints K GLG → ℂ) (hk : Continuous k) (hK : HasCompactSupport k)
    (l : List ({v // v ∉ V} × Fin 3 × Bool)) :
    let R := canonicalL2BoundedRightAction (isConnectedReductive_generalLinear K (Fin 2))
    let L := {v // v ∉ V} × Fin 3 × Bool
    let k' := kpTraceInsertWord (X := fun s : L => FiniteLocalGL K 2 s.1.val)
      (fun s => sphericalHaar (padicField s.1.val) 1) (fun s => ⇑(kpLinearPlaceMap K 1 s.1.val))
      (fun s => ⇑(kpTraceLinearLetter (r := 1) s)) l k
    Continuous k' ∧ HasCompactSupport k' ∧ ∀ x,
      kpTraceAmbientWord (r := 1) l (∫ y, k y • R y x ∂Measure.haar) =
        ∫ y, k' y • R y x ∂Measure.haar := by
  intro R L k'
  let e := adelicHomeomorph K 2
  let X := fun s : L => FiniteLocalGL K 2 s.1.val
  let mLocal := fun s : L => sphericalHaar (padicField s.1.val) 1
  let j := fun s : L => ⇑(kpLinearPlaceMap K 1 s.1.val)
  let d := fun s : L => ⇑(kpTraceLinearLetter (r := 1) s)
  have hj (s : L) : Continuous (j s) := by
    have h := e.symm.continuous.comp (kpTraceLinearCoordinate.continuous (r := 1) s.1.val)
    change Continuous (fun x => e.symm (e (j s x))) at h
    simpa only [ContinuousMulEquiv.symm_apply_apply] using h
  have hd : ∀ s, Continuous (d s) := fun s => (kpTraceLinearLetter (r := 1) s).continuous
  have hD : ∀ s, HasCompactSupport (d s) := fun s => (kpTraceLinearLetter (r := 1) s).hasCompactSupport
  have h := kpTraceInsertWord.test (X := X) mLocal hj hd hD hk hK l
  refine ⟨h.1, h.2, fun x => ?_⟩
  have hx : Continuous fun y => R y x :=
    continuous_canonicalL2RightAction_orbit (isConnectedReductive_generalLinear K (Fin 2)) x
  have hsf : ∀ s : L, SigmaFinite (mLocal s) := fun s => by
    have := sphericalHaar_isHaar (padicField s.1.val) 1
    have : SecondCountableTopology (FiniteLocalGL K 2 s.1.val) := inferInstance
    have : LocallyCompactSpace (FiniteLocalGL K 2 s.1.val) := inferInstance
    change SigmaFinite (sphericalHaar (padicField s.1.val) 1)
    infer_instance
  exact wordIntegral (X := X) mLocal j d Measure.haar R x hx hj hd hD hk hK
    (kpTraceAmbientLetter (r := 1)) (fun s y => kpTraceAmbientLetter.apply s y) l

/-- Compute the ordinary Hecke word directly with the full Haar measure. -/
theorem kpOrdinaryWordConvolution : KPOrdinaryWordConvolutionStatement := by
  intro K _ _ _ V g f F a t e R
  refine ⟨initialTest V g f, ?_⟩
  intro l k
  have ht := kpLinearRestrictedTest_regular V g F
  have h := ordinaryIntegral V _ ht.1.1 ht.2.1 (tameLetters l)
  dsimp only [k]
  rw [insertedTest V g f (tameLetters l)]
  refine ⟨h.1, h.2.1, fun x => ?_⟩
  have hl := ordinaryWordOperator.letters V (kpLinearRestrictedAction V g F)
    (kpLinearRestrictedAction_fixed V g F) l
  refine (DFunLike.congr_fun hl x).trans ?_
  rw [_root_.smul_apply]
  exact congrArg (jointMomentScale V l • ·) (h.2.2 x)
end Action

end Langlands.KazhdanPatterson
