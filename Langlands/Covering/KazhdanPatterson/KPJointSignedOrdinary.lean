import Langlands.Covering.KazhdanPatterson.KPJointPeriodLinearity
import Langlands.Covering.KazhdanPatterson.KPJointSignedSource
import Langlands.Covering.KazhdanPatterson.KPRankTwoSplitAffineOrbit
import Langlands.Covering.KazhdanPatterson.KPRankTwoFixedLevelTraceClass
import Langlands.Covering.KazhdanPatterson.KPLinearSingularDetection

/-! # Ordinary spectral expansion for the signed archimedean pair -/
noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj NNReal CompactlySupported
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Global.GeneralLinearStandardFamily Langlands.Global.RestrictionSplitCentre
  Langlands.GeneralLinear.BlockShape Langlands.Correspondence Langlands.Unramified
  Langlands.Conductor.UnramifiedPrincipalSeries CompletionPadic

variable {F : Type} [Field F] [NumberField F]
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Global.ArthurParabolicSpaces
  Langlands.Global.ArthurTruncation Langlands.Aubert.General.RepresentedParabolic

local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin (1+1)) (CommRingCat.of F)
local notation "H" => AdelicGroupPoints F G
local notation "𝓕" => family F 2
private local instance : IsAffine (G).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin (1+1)) _
private local instance : Smooth (G).X.hom := GroupScheme.GeneralLinear.smoothStatement (Fin (1+1)) _
attribute [local instance] StandardParabolicFamily.isClosedImmersion_p
open Filter Langlands.GroupScheme.RealTorusSpace
open scoped Classical Real _root_.Topology
local notation "ι₀" => StandardParabolicFamily.i 𝓕
local notation "ν₀" => StandardParabolicFamily.ν 𝓕
open Langlands.TraceFormula Langlands.Analysis.OperatorIdeals
  Langlands.Global.AdelicBlockEisensteinGeometry
open Langlands.Automorphic.DiscreteHeckeIsolation
local notation "L₂" => CanonicalL2 F 1
open Langlands.Global.GeneralLinearGroupPoints Langlands.QuotientIntegration KTheory
local notation "N" => AdelicGL.determinantNormOne F (1+1)
local notation "Δ" => adelicDeterminantNormOneRational F (1+1)
local notation "δ₀" => Measure.map (normOneAdelicHomeomorph F (1+1))
  (Measure.haar : Measure (normOneSubgroup F G))
local notation "θ" => MonoidHom.id (↥N)
set_option quotPrecheck false
local notation "A" => (∀ v : NumberField.InfinitePlace F, GeneralLinear 2 (placeCompletion F (.inr v))) → ℂ
local notation "P" => ∀ v : FinitePlace F, GeneralLinear 2 (placeCompletion F (.inl v)) → ℂ
private local instance : MeasurableSpace (LeftQuotient Δ) := borel _
private local instance : BorelSpace (LeftQuotient Δ) := ⟨rfl⟩
private local instance : MeasurableSpace ℝ≥0ˣ := borel _
private local instance : BorelSpace ℝ≥0ˣ := ⟨rfl⟩
variable (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure]
open KPTraceCoverData Langlands.Analysis Langlands.ClassFieldTheory.Global.Artin
open GlobalClassFieldTheory.Reciprocity IsDedekindDomain
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable (V : Finset (FinitePlace F))
local notation "W" => {v // v ∉ V}
local notation "Words" => List (W × ℕ × ℤ)
variable [T2Space (AdelicGL F 2)]
  [MeasurableSpace (AdelicGL.determinantNormOne F (1+1))]
  [BorelSpace (AdelicGL.determinantNormOne F (1+1))]
  [LocallyCompactSpace (AdelicGL.determinantNormOne F (1+1))]
  [SecondCountableTopology (AdelicGL.determinantNormOne F (1+1))]

/-- A common compact truncation admitting the ordinary spectral expansion for all
presentations with trace-class discrete compression. -/
def HasOrdinaryPeriodExpansion (C : ℝ → Set (LeftQuotient Δ)) : Prop :=
  (∀ R, IsCompact (C R)) ∧
  ∀ (V : Finset (FinitePlace F)) (a : A) (f : P) (d : ℂ) (B : L₂ →L[ℂ] L₂),
    kpJointOrdinaryPresentation V α (δ₀) a f d B → IsTraceClass (ordinaryDiscrete (K := F) B) →
    SpectralAsymptotic V (ordinaryJointDiscrete V B) (ordinaryJointPeriod α V C a f d)

variable (F) in
theorem exists_hasOrdinaryPeriodExpansion [(δ₀).IsHaarMeasure] :
    ∃ (K : Subgroup H) (hK : IsIwasawaCompact (Standard.parabolicHom ι₀ ν₀ ∅) K)
      (hρ : Function.Bijective (restrictToTorus F ι₀ ν₀ ∅)) (b : InfiniteAdelicGroupPoints F G),
      IsMaximalCompactSubgroup F G K ∧
      HasOrdinaryPeriodExpansion α (splitQuotientCutoff F hK hρ (ofInfinite F G b)) := by
  obtain ⟨K,hK,hρ,b,hmax,h⟩ := exists_ordinaryJointAsymptotic F α
  exact ⟨K,hK,hρ,b,hmax,isCompact_splitQuotientCutoff F hK hρ _,h⟩

omit [T2Space (AdelicGL F 2)]
  [MeasurableSpace (AdelicGL.determinantNormOne F (1+1))]
  [BorelSpace (AdelicGL.determinantNormOne F (1+1))]
  [LocallyCompactSpace (AdelicGL.determinantNormOne F (1+1))]
  [SecondCountableTopology (AdelicGL.determinantNormOne F (1+1))] in
theorem ordinaryJointDiscrete_combo (B₁ B₂ : L₂ →L[ℂ] L₂) (c : ℂ)
    (h₁ : IsTraceClass (ordinaryDiscrete (K := F) B₁))
    (h₂ : IsTraceClass (ordinaryDiscrete (K := F) B₂)) :
    ordinaryJointDiscrete V (B₁ + c • B₂) = fun l =>
      ordinaryJointDiscrete V B₁ l + c * ordinaryJointDiscrete V B₂ l := by
  funext l
  have he : ordinaryDiscrete (K := F) (ordinaryWordOperator V l * (B₁ + c • B₂)) =
      ordinaryDiscrete (K := F) (ordinaryWordOperator V l * B₁) +
      c • ordinaryDiscrete (K := F) (ordinaryWordOperator V l * B₂) := by
    rw [mul_add, mul_smul_comm]
    apply ContinuousLinearMap.ext
    intro x
    simp only [ordinaryDiscrete, ContinuousLinearMap.comp_apply, _root_.add_apply,
      _root_.smul_apply, map_add, map_smul]
  unfold ordinaryJointDiscrete
  rw [he, operatorTrace_add _ _ (discrete_word_traceClass B₁ h₁ l)
    (isTraceClass_smul c _ (discrete_word_traceClass B₂ h₂ l)), operatorTrace_smul_any]

variable {α V} {C : ℝ → Set (LeftQuotient (adelicDeterminantNormOneRational F (1+1)))}

/-- Combine two presentations at the same finite test and normalization. The
operators only need separate factorizations into pairs of test operators. -/
theorem HasOrdinaryPeriodExpansion.combo (h : HasOrdinaryPeriodExpansion α C)
    {a b : A} {f : P} {d : ℂ} {B₁ B₂ : L₂ →L[ℂ] L₂} (c : ℂ)
    (ha : kpJointOrdinaryPresentation V α (δ₀) a f d B₁)
    (hb : kpJointOrdinaryPresentation V α (δ₀) b f d B₂)
    (h₁ : IsTraceClass (ordinaryDiscrete (K := F) B₁))
    (h₂ : IsTraceClass (ordinaryDiscrete (K := F) B₂)) :
    SpectralAsymptotic V (ordinaryJointDiscrete V (B₁ + c • B₂))
      (ordinaryJointPeriod α V C (fun x => a x + c * b x) f d) := by
  have hp : ordinaryJointPeriod α V C (fun x => a x + c * b x) f d = fun R l =>
      ordinaryJointPeriod α V C a f d R l + c * ordinaryJointPeriod α V C b f d R l := by
    funext R l
    obtain ⟨ha',hA,_⟩ := ha.2 l
    obtain ⟨hb',hB,_⟩ := hb.2 l
    exact ordinaryJointPeriod_combo α V C h.1 a b f c d R l ha' hA hb' hB
  rw [hp, ordinaryJointDiscrete_combo V B₁ B₂ c h₁ h₂]
  simpa only [neg_mul, sub_neg_eq_add] using
    (h.2 V a f d B₁ ha h₁).sub ((h.2 V b f d B₂ hb h₂).scale (-c))


open Langlands.HarmonicAnalysis Langlands.BaseChange Langlands.Automorphic
open KPSphericalCuspidalFamily ArchimedeanGL ArchimedeanUnitary KPArchRadial RestrictedTensor
open NumberField hiding FinitePlace InfinitePlace
variable (n : ℕ) [NeZero n] (V)
    [(Measure.map (normOneAdelicHomeomorph F (1+1))
      (Measure.haar : Measure (normOneSubgroup F (GroupScheme.GeneralLinear.groupScheme (Fin (1+1)) (CommRingCat.of F))))).IsHaarMeasure]
open Langlands.HarmonicAnalysis _root_.MeasureTheory.Measure
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
local notation "Y" => FiniteAdelicGL F 2
private local instance : T2Space Y := finiteAdelicGL_t2Space F 2
private local instance : SecondCountableTopology Y :=
  (finiteHomeomorph F 2).symm.toHomeomorph.secondCountableTopology

variable [MeasurableSpace (FiniteAdelicGL F 2)] [BorelSpace (FiniteAdelicGL F 2)]
    (ν : Measure (FiniteAdelicGL F 2)) [ν.IsHaarMeasure]
    [∀ w : V, MeasurableSpace (GeneralLinear 2 (HeightOneSpectrum.adicAbv F w.val).Completion)]
    [∀ w : V, BorelSpace (GeneralLinear 2 (HeightOneSpectrum.adicAbv F w.val).Completion)]
    (m : ∀ w : V, Measure (GeneralLinear 2 (HeightOneSpectrum.adicAbv F w.val).Completion))
    [∀ w, (m w).IsHaarMeasure]
    (hv : ∀ w : {v : FinitePlace F // v ∉ V},
        (Sum.inl w.val : KTheory.NumberFieldPlace F) ∈ kpNumberFieldTamePlaces (K := F) n)
variable (b : ∀ w : FinitePlace F, FiniteCompletion F w ≃+* (HeightOneSpectrum.adicAbv F w).Completion)
    (hb : ∀ w, Continuous (b w) ∧ Continuous (b w).symm)
    (hbK : ∀ w (x : F), b w (algebraMap F _ x) = algebraMap F _ x)
    (f : ∀ v : V, SchwartzBruhat (GeneralLinear 2 (HeightOneSpectrum.adicAbv F v.val).Completion))
private local instance : SecondCountableTopology (InfiniteAdelicGL F (1 + 1)) := infiniteGL_secondCountableTopology F 2
variable [MeasurableSpace (InfiniteAdelicGL F (1 + 1))] [BorelSpace (InfiniteAdelicGL F (1 + 1))]
    (β : Measure (InfiniteAdelicGL F (1 + 1))) [β.IsHaarMeasure]
attribute [local instance] trivialCoefficientAction
variable {hζ : (primitiveRoots n F).Nonempty} {D : KPTraceCoverData hζ 2 0}
    {u : ∀ v : FinitePlace F, (D.datum.localCocycle (.inl v)).Extension → ℂ}
    [CompactSpace (AdeleQuotient F)]
variable {𝕜 : Type} [RCLike 𝕜] (p : ArchimedeanPlaceModel F 𝕜)
  [MeasurableSpace (Matrix.unitaryGroup (Fin 2) 𝕜)] [BorelSpace (Matrix.unitaryGroup (Fin 2) 𝕜)]
  (s : KPSplitPair F)
local notation "g₀" => kpJointFiniteLinear V (fun v => f v)
local notation "d₀" => kpJointLinearNormalization n V ν m hv β α (δ₀)

include hbK in
/-- On the common cutoff, the two ordinary correlations give the expansion for
exactly the signed source occurring in the archimedean transfer. -/
theorem HasOrdinaryPeriodExpansion.signed (h : HasOrdinaryPeriodExpansion α C)
    (hfix : KPRankTwoFixedLevelTraceClassStatement)
    (hf : kpJointFiniteData D g₀ u) (hs : kpJointFiniteSchwartz D g₀ u)
    (ht : kpJointFiniteUnits D g₀ u) :
    let t := s.tests F (factors p)
    SpectralAsymptotic V (ordinaryJointDiscrete V
      (kpSignedAmbientTest F 1 V b hb m β t.1 t.2 s.coeff f))
      (ordinaryJointPeriod α V C (signedJointSource p β s) g₀ d₀) := by
  intro t
  have hp (φ : SmoothCompactKernel F 2) :=
    kpAmbientTest.presentation n V α (δ₀) ν m hv b hb hbK f β φ hf hs ht
  have hd (φ : SmoothCompactKernel F 2) := kpAmbientTest_discrete_traceClass F V b hb m β hfix φ f
  rw [signedJointSource_eq]
  exact h.combo s.coeff (hp t.1) (hp t.2) (hd t.1) (hd t.2)

end Langlands.KazhdanPatterson.RankTwoMoments
