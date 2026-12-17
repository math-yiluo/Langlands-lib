import Langlands.Covering.KazhdanPatterson.KPJointArchAverage
import Langlands.Covering.KazhdanPatterson.KPJointLinearIntegral

/-! # Ordinary selected tests and the global convolution -/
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
local notation "R" => canonicalL2BoundedRightAction hGL
local notation "ι" => (adelicHomeomorph K (1 + 1)).symm.toMonoidHom.comp (AdelicGL.ofFinite K (1 + 1))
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
local notation "k" => finiteLinearTensor (kpJointFiniteLinear V (fun v => f v))
local notation "c" => (kpJointLinearMass n V ν m hv : ℂ)

omit [ν.IsHaarMeasure] in
private theorem finite_value (g : Y → ℂ) (hg : Integrable g ν) (x : H) :
    kpJointLinearFinite ν g hg x = ∫ y, g y • R (ι y) x ∂ν := by
  rfl

open scoped NNReal
private local instance : MeasurableSpace ℝ≥0ˣ := borel _
private local instance : BorelSpace ℝ≥0ˣ := ⟨rfl⟩
private local instance : SecondCountableTopology (InfiniteAdelicGL K (1 + 1)) := infiniteGL_secondCountableTopology K 2
variable [MeasurableSpace (InfiniteAdelicGL K (1 + 1))] [BorelSpace (InfiniteAdelicGL K (1 + 1))]
    (β : Measure (InfiniteAdelicGL K (1 + 1))) [β.IsHaarMeasure]
    (φ : SmoothCompactKernel K (1 + 1))
local notation "a" => ((kpJointArchTest β φ).val.val ∘ (jointCoordinates K).symm)

omit [MeasurableSpace (FiniteAdelicGL K 2)] [BorelSpace (FiniteAdelicGL K 2)] in
private theorem arch_value [CompactSpace (AdeleQuotient K)]
    (ha : Integrable (a ∘ jointCoordinates K) β) :
    kpJointLinearArch β (a ∘ jointCoordinates K) ha = kpJointArchSquare β φ := by
  have he : a ∘ jointCoordinates K = (kpJointArchTest β φ).val.val :=
    funext fun x => congrArg (kpJointArchTest β φ).val.val ((jointCoordinates K).symm_apply_apply x)
  rw [kpJointArchSquare.integrated]
  generalize a ∘ jointCoordinates K = u at ha he ⊢
  subst u
  exact kpJointLinearArch.kernel β _ _

set_option maxHeartbeats 1600000 in
include hbK in
theorem kpAmbientTest.selected_finite (hk : Continuous k) (hf : Integrable k ν) (x : H) :
    kpAmbientTest K 1 V b hb m β φ f x = c • (kpJointLinearFinite ν k hf (kpJointArchSquare β φ x)) := by
  exact (kpAmbientTest.finite_apply n V ν m hv b hb hbK f β hk φ x).trans
    (congrArg (c • ·) (finite_value ν k hf (kpJointArchSquare β φ x)).symm)

variable [T2Space (AdelicGL K 2)]
    [SecondCountableTopology (AdelicGL.determinantNormOne K (1 + 1))]
    [LocallyCompactSpace (AdelicGL.determinantNormOne K (1 + 1))]
    [MeasurableSpace (AdelicGL.determinantNormOne K (1 + 1))]
    [BorelSpace (AdelicGL.determinantNormOne K (1 + 1))]
    (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure]
    (δ₀ : Measure (AdelicGL.determinantNormOne K (1 + 1))) [δ₀.IsHaarMeasure]
local notation "d" => kpJointLinearScale α δ₀ β ν

/-- Haar factor from the selected product to the split-normalized ordinary operator. -/
def kpJointLinearNormalization : ℂ := c / d

theorem kpJointLinearNormalization_ne_zero :
    kpJointLinearNormalization n V ν m hv β α δ₀ ≠ 0 :=
  div_ne_zero (Complex.ofReal_ne_zero.mpr (kpJointLinearMass_pos n V ν m hv).ne')
    (kpJointLinearScale_ne_zero α δ₀ β ν)

local notation "F" => kpJointFiniteLinear V (fun v => f v)
local notation "H₂" => Lp ℂ 2 (canonicalMeasure K (GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of K)))

private theorem normalized_action (ht : Continuous (kpJointFullLinearTest a F))
    (hT : HasCompactSupport (kpJointFullLinearTest a F))
    (ha : Integrable (a ∘ jointCoordinates K) β) (hf : Integrable k ν) (x : H₂) :
    c • kpJointLinearFinite ν k hf (kpJointLinearArch β (a ∘ jointCoordinates K) ha x) =
      kpJointLinearNormalization n V ν m hv β α δ₀ • kpJointLinearOperator α δ₀ ht hT x := by
  rw [kpJointLinearOperator.product α δ₀ ht hT β ν ha hf, _root_.smul_apply, mul_apply_eq_comp,
    kpJointLinearNormalization, smul_smul, div_mul_cancel₀ _ (kpJointLinearScale_ne_zero α δ₀ β ν)]

set_option maxHeartbeats 1600000 in
include hbK in
theorem kpAmbientTest.selected [CompactSpace (AdeleQuotient K)] (hk : Continuous k)
    (hK : HasCompactSupport k) (ht : Continuous (kpJointFullLinearTest a F))
    (hT : HasCompactSupport (kpJointFullLinearTest a F)) (x : H) :
    kpAmbientTest K 1 V b hb m β φ f x =
      kpJointLinearNormalization n V ν m hv β α δ₀ • kpJointLinearOperator α δ₀ ht hT x := by
  have ha : Integrable (a ∘ jointCoordinates K) β := by
    have he : a ∘ jointCoordinates K = (kpJointArchTest β φ).val.val :=
      funext fun x => congrArg (kpJointArchTest β φ).val.val ((jointCoordinates K).symm_apply_apply x)
    rw [he]
    exact (ArchimedeanGL.continuous K 2 _).integrable_of_hasCompactSupport (kpJointArchTest β φ).property
  have hf : Integrable k ν := hk.integrable_of_hasCompactSupport hK
  refine (kpAmbientTest.selected_finite n V ν m hv b hb hbK f β φ hk hf x).trans ?_
  exact (congrArg (fun y : H₂ => c • kpJointLinearFinite ν k hf y)
    (DFunLike.congr_fun (arch_value β φ ha).symm x)).trans
      (normalized_action n V ν m hv f β φ α δ₀ ht hT ha hf x)

end Langlands.KazhdanPatterson
