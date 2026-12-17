import Langlands.Covering.KazhdanPatterson.KPJointLinearTail
import Langlands.Covering.KazhdanPatterson.KPJointTensorPullback
import Langlands.Covering.KazhdanPatterson.KPLinearAmbientTest

/-! # The ordinary ambient test as a finite adelic integral -/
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

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (1 + 1)) (CommRingCat.of K)
local notation "hGL" => isConnectedReductive_generalLinear K (Fin (1 + 1))
open KPSphericalCuspidalFamily Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000
set_option quotPrecheck false
local notation "H" => Lp ℂ 2 (canonicalMeasure K GLG)
open GeneralLinearGroupPoints ArchimedeanGL ArchimedeanUnitary KPArchRadial RestrictedTensor
open KTheory GlobalClassFieldTheory.Reciprocity IsDedekindDomain Langlands.ClassFieldTheory.Global.Artin
open NumberField hiding FinitePlace InfinitePlace
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
variable (n : ℕ) [NeZero n] (V : Finset (FinitePlace K))
local notation "W" => {v : FinitePlace K // v ∉ V}
local notation "I" => KTheory.NumberFieldPlace K
local notation "J" => adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) 2
local notation "L" => fun v : FinitePlace K => GeneralLinear 2 (HeightOneSpectrum.adicAbv K v).Completion
local notation "U" => kpJointTail J V
local notation "R" => canonicalL2BoundedRightAction hGL
local notation "ι" => (adelicHomeomorph K (1 + 1)).symm.toMonoidHom.comp (AdelicGL.ofFinite K (1 + 1))
open Langlands.HarmonicAnalysis _root_.MeasureTheory.Measure
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  LocalFieldTopology.generalLinear_secondCountableTopology

section Law
variable (B : Type) [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [CompactSpace B] [MeasurableSpace B] [BorelSpace B]

/-- Haar probability on the compact product of outside levels. -/
def kpJointTailLaw : Measure B := Measure.haarMeasure ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
instance : (kpJointTailLaw B).IsHaarMeasure := by unfold kpJointTailLaw; infer_instance
instance : IsProbabilityMeasure (kpJointTailLaw B) := ⟨Measure.haarMeasure_self⟩
end Law

local notation "Y" => FiniteAdelicGL K 2
private local instance : T2Space Y := finiteAdelicGL_t2Space K 2
private local instance : SecondCountableTopology Y :=
  (finiteHomeomorph K 2).symm.toHomeomorph.secondCountableTopology
private local instance : MeasurableSpace U := borel _
private local instance : BorelSpace U := ⟨rfl⟩
private local instance : SecondCountableTopology U := by
  let := finitePlace_countable K
  let : ∀ w : W, SecondCountableTopology (J (.inl w.val)) := fun w => by
    have : SecondCountableTopology (GeneralLinear 2 (placeCompletion K (.inl w.val))) :=
      inferInstanceAs (SecondCountableTopology (L w.val))
    exact TopologicalSpace.Subtype.secondCountableTopology _
  infer_instance

variable [MeasurableSpace (FiniteAdelicGL K 2)] [BorelSpace (FiniteAdelicGL K 2)]
    (ν : Measure (FiniteAdelicGL K 2)) [ν.IsHaarMeasure]
    [∀ w : V, MeasurableSpace (GeneralLinear 2 (HeightOneSpectrum.adicAbv K w.val).Completion)]
    [∀ w : V, BorelSpace (GeneralLinear 2 (HeightOneSpectrum.adicAbv K w.val).Completion)]
    (m : ∀ w : V, Measure (GeneralLinear 2 (HeightOneSpectrum.adicAbv K w.val).Completion))
    [∀ w, (m w).IsHaarMeasure]
    (hv : ∀ w : {v : FinitePlace K // v ∉ V},
        (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)

/-- Factor converting finite adelic Haar to selected local Haar times outside probability. -/
def kpJointLinearMass : ℝ :=
  letI := compact_kpJointLinearTail n V hv
  (kpJointLinearCoordinates n V hv).scale (kpJointTailLaw U) (Measure.pi m) ν

theorem kpJointLinearMass_pos : 0 < kpJointLinearMass n V ν m hv := by
  let := compact_kpJointLinearTail n V hv
  exact (kpJointLinearCoordinates n V hv).scale_pos (kpJointTailLaw U) (Measure.pi m) ν

variable (b : ∀ w : FinitePlace K, FiniteCompletion K w ≃+* (HeightOneSpectrum.adicAbv K w).Completion)
    (hb : ∀ w, Continuous (b w) ∧ Continuous (b w).symm)
    (hbK : ∀ w (x : K), b w (algebraMap K _ x) = algebraMap K _ x)
    (f : ∀ v : V, SchwartzBruhat (GeneralLinear 2 (HeightOneSpectrum.adicAbv K v.val).Completion))
local notation "k" => finiteLinearTensor (kpJointFiniteLinear V (fun v => f v))
local notation "c" => (kpJointLinearMass n V ν m hv : ℂ)

include hbK in
theorem kpAmbientTestProduct.finite (hk : Continuous k) (x : H) :
    kpAmbientTestProduct K 1 V b hb m f (fixedProjection (kpJointLinearTailAction n V) x) =
      c • ∫ y, k y • R (ι y) x ∂ν := by
  let := compact_kpJointLinearTail n V hv
  have hp := kpJointTensorPullback.linear V hv (fun v => f v)
  have hh := (kpJointLinearCoordinates n V hv).test_product (A := AdelicGroupPoints K GLG) (E := H) (kpJointTailLaw U) ν m ι R
    (norm_canonicalL2RightAction hGL)
    (fun y => (continuous_canonicalL2RightAction_orbit hGL y).comp
      ((adelicHomeomorph K (1 + 1)).symm.continuous.comp (AdelicGL.ofFinite K (1 + 1)).continuous))
    (fun v : V => kpLinearTestPlace v.val (b v.val) 1)
    (fun v => kpAmbientTestPlace_continuous K 1 v.val (b v.val) (hb v.val))
    (fun v z => kpJointLinearMap_single n V v z (b v.val) (hb v.val).1 (hbK v.val))
    k hk hp.1 f hp.2 x
  exact hh

variable [MeasurableSpace (InfiniteAdelicGL K (1 + 1))] [BorelSpace (InfiniteAdelicGL K (1 + 1))]
    (β : Measure (InfiniteAdelicGL K (1 + 1))) [β.IsHaarMeasure]

include hbK in
theorem kpAmbientTest.finite_apply (hk : Continuous k) (φ : SmoothCompactKernel K (1 + 1)) (x : H) :
    kpAmbientTest K 1 V b hb m β φ f x = c • ∫ y, k y • R (ι y) (kpJointArchSquare β φ x) ∂ν := by
  have he : kpAmbientArchSquare K 1 V β φ x =
      fixedProjection (kpJointLinearTailAction n V) (kpJointArchSquare β φ x) :=
    DFunLike.congr_fun (kpAmbientArchSquare.tail n V β hv φ) x
  exact (congrArg (kpAmbientTestProduct K 1 V b hb m f) he).trans
    (kpAmbientTestProduct.finite n V ν m hv b hb hbK f hk (kpJointArchSquare β φ x))

end Langlands.KazhdanPatterson
