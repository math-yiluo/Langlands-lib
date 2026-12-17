import Langlands.Covering.KazhdanPatterson.KPRankTwoOrdinaryCutoff
import Langlands.Covering.KazhdanPatterson.KPRankTwoPeriodKernel
import Langlands.Covering.KazhdanPatterson.KPJointLinearOperator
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
attribute [local irreducible] inducedHilbertSpace relativeSymmetricFamilySpace
local notation "hG" => (StandardParabolicFamily.connectedReductive 𝓕)
local notation "hi" => (StandardParabolicFamily.maximalSplit 𝓕)
local notation "D" => (StandardParabolicFamily.coroots 𝓕)
local notation "α₀" => Subtype.val (borelRoot F)
local notation "ι₀" => StandardParabolicFamily.i 𝓕
local notation "ν₀" => StandardParabolicFamily.ν 𝓕
open Langlands.TraceFormula Langlands.Analysis.OperatorIdeals
  Langlands.Global.AdelicBlockEisensteinGeometry
local notation "hGL" => isConnectedReductive_generalLinear F (Fin (1+1))
local notation "K₀" => standardCompactPoints F 2
local notation "Γ" => canonicalRationalSubgroup F G
local notation "Y" => CanonicalQuotient F G
local notation "μ" => canonicalMeasure F G
local notation "τ" => LeftCosetSpace.rightTranslate Γ
local notation "Disc" => discreteSpectrum F G hGL
open Langlands.Automorphic.DiscreteHeckeIsolation
local notation "L₂" => CanonicalL2 F 1
open Langlands.Global.GeneralLinearGroupPoints Langlands.QuotientIntegration KTheory
local notation "N" => AdelicGL.determinantNormOne F (1+1)
local notation "Δ" => adelicDeterminantNormOneRational F (1+1)
local notation "δ₀" => Measure.map (normOneAdelicHomeomorph F (1+1))
  (Measure.haar : Measure (normOneSubgroup F G))
local notation "e" => adelicHomeomorph F (1+1)
local notation "hn" => Nat.succ_ne_zero 1
local notation "j₀" => periodQuotientHomeomorph F 1
local notation "θ" => MonoidHom.id (↥N)
set_option quotPrecheck false
local notation "A" => (∀ v : NumberField.InfinitePlace F, GeneralLinear 2 (placeCompletion F (.inr v))) → ℂ
local notation "P" => ∀ v : FinitePlace F, GeneralLinear 2 (placeCompletion F (.inl v)) → ℂ
private local instance : MeasurableSpace (LeftQuotient Δ) := borel _
private local instance : BorelSpace (LeftQuotient Δ) := ⟨rfl⟩
private local instance : MeasurableSpace ℝ≥0ˣ := borel _
private local instance : BorelSpace ℝ≥0ˣ := ⟨rfl⟩
variable (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure]

section Test
variable {a : (∀ v : NumberField.InfinitePlace F, GeneralLinear 2 (placeCompletion F (.inr v))) → ℂ}
  {f : ∀ v : FinitePlace F, GeneralLinear 2 (placeCompletion F (.inl v)) → ℂ} (hk : Continuous (kpJointFullLinearTest a f))
  (hs : HasCompactSupport (kpJointFullLinearTest a f))

/-- The ordinary joint test on adelic scheme points before taking a split average. -/
def jointPeriodTest : C_c(H, ℂ) :=
  ⟨⟨kpJointFullLinearTest a f ∘ (e), hk.comp (e).continuous⟩, hs.comp_homeomorph (e).toHomeomorph⟩

theorem jointPeriodTest_average :
    ⇑(ordinarySplitAverage α hn (jointPeriodTest hk hs)) = kpJointLinearTest (kpJointSplitSource α a) f := by
  funext y
  rw [kpJointLinearTest_splitSource]
  change (∫ t, kpJointFullLinearTest a f (e ((e).symm (kpTraceNormSplit hn (t,y)))) ∂α) = _
  simp only [ContinuousMulEquiv.apply_symm_apply, kpJointFullLinearTest_split]

end Test

variable [T2Space (AdelicGL F 2)]
  [MeasurableSpace (AdelicGL.determinantNormOne F (1+1))]
  [BorelSpace (AdelicGL.determinantNormOne F (1+1))]
  [LocallyCompactSpace (AdelicGL.determinantNormOne F (1+1))]
  [SecondCountableTopology (AdelicGL.determinantNormOne F (1+1))]

omit [T2Space (AdelicGL F 2)] in
/-- Pointwise rational matrix sum on any canonical class. -/
theorem jointPeriod_sum [(δ₀).IsHaarMeasure] {a : A} {f : P}
    (hk : Continuous (kpJointFullLinearTest a f)) (hs : HasCompactSupport (kpJointFullLinearTest a f))
    (x : Y) :
    let y := periodBase hn x
    let w := fun q : RationalGL F 2 =>
      kpJointLinearTest (kpJointSplitSource α a) f (y⁻¹ * (kpTraceNormOneEmbedding F 2 q * y))
    Summable w ∧ kpTraceLinearSplitScale F 1 α 1 * canonicalPeriod hGL (jointPeriodTest hk hs) x =
      ∑' q, w q := by
  intro y w
  have hw : periodTerm α hn (jointPeriodTest hk hs) x = w := by
    funext q
    exact congrFun (jointPeriodTest_average α hk hs) (y⁻¹ * (kpTraceNormOneEmbedding F 2 q * y))
  obtain ⟨h₁,h₂⟩ := canonicalPeriod_split α hn (jointPeriodTest hk hs) x
  rw [hw] at h₁ h₂
  refine ⟨h₁, ?_⟩
  rw [h₂, ← mul_assoc, mul_comm (kpTraceLinearSplitScale F 1 α 1),
    periodHaarFactor_mul_splitScale, one_mul]

omit [T2Space (AdelicGL F 2)] in
/-- Cancellation for arbitrary ordinary joint data, including word-modified finite factors. -/
theorem jointPeriod_cutoff [(δ₀).IsHaarMeasure] {a : A} {f : P}
    (hk : Continuous (kpJointFullLinearTest a f)) (hs : HasCompactSupport (kpJointFullLinearTest a f))
    (C : Set Y) :
    kpTraceLinearSplitScale F 1 α 1 *
        (∫ x in C, canonicalPeriod hGL (jointPeriodTest hk hs) x ∂μ) =
      ∫ q in (j₀) ⁻¹' C, twistedKernelDiagonal Δ θ (fun _ h => h)
        (kpJointLinearTest (kpJointSplitSource α a) f) q ∂ordinaryPeriodMeasure F 1 := by
  rw [ordinaryPeriod_cutoff α (jointPeriodTest hk hs), jointPeriodTest_average]

variable (F) in
/-- Ordinary spectral cutoff expansion evaluated on any scalar multiple of
an ordinary joint convolution that realizes the given word. -/
def OrdinaryJointCutoffExpansion [(δ₀).IsHaarMeasure] : Prop :=
  ∃ (K : Subgroup H) (hK₀ : IsIwasawaCompact (Standard.parabolicHom ι₀ ν₀ ∅) K)
    (hρ : Function.Bijective (restrictToTorus F ι₀ ν₀ ∅)) (b : InfiniteAdelicGroupPoints F G),
    IsMaximalCompactSubgroup F G K ∧
    let C := fun R => τ (ofInfinite F G b) ⁻¹' canonicalHeightCutoff hG hi hK₀ hρ α₀ (corootVector D α₀) R
    ∃ hm : ∀ R, MeasurableSet (C R), (∀ R, IsCompact (C R)) ∧
    Tendsto (fun R => μ (C R)ᶜ) atTop (𝓝 0) ∧
    ∀ V : Finset (FinitePlace F),
    let W := {v // v ∉ V}
    let Words := List (W × ℕ × ℤ)
    ∃ (I : Type) (z : I → W → Pair),
      (∀ j w, Hermitian (z j w) ∧ ‖trace (z j w)‖ ≤ 2) ∧ (∀ j, IsHeckePair V (z j)) ∧
      ∀ (u v : C_c(H, ℂ)), IsAdelicTestFunction F G u → LeftFixedAtInfinity K₀ u → LeftFixedOutside V u →
      IsAdelicTestFunction F G v → LeftFixedAtInfinity K₀ v →
      ∀ (B : L₂ →L[ℂ] L₂) (a : ℂ), B = a • (ordinaryAction u * (ordinaryAction v).adjoint) →
      ∃ (c : I → ℂ) (J₀ : ℝ → Words → ℂ), Summable c ∧ LineAsymptotic atTop id J₀ ∧
        ∀ (l : Words),
        let T := ordinaryWordOperator V l * B
        IsTraceClass (ordinaryDiscrete (K := F) T) →
        ∀ (a₀ : A) (f : P) (hk : Continuous (kpJointFullLinearTest a₀ f))
          (hs : HasCompactSupport (kpJointFullLinearTest a₀ f)) (d : ℂ),
          T = d • kpJointLinearOperator α (δ₀) hk hs → ∀ R,
          ordinaryCutoffTrace (K := F) T (hm R) + J₀ R l + (∑' i, word l (z i) * c i) =
            d * ∫ q in (j₀) ⁻¹' C R, twistedKernelDiagonal Δ θ (fun _ h => h)
              (kpJointLinearTest (kpJointSplitSource α a₀) f) q ∂ordinaryPeriodMeasure F 1

variable (F) in
theorem ordinaryJointCutoffExpansion [(δ₀).IsHaarMeasure] : OrdinaryJointCutoffExpansion F α := by
  obtain ⟨K,hK₀,hρ,b,hK,hm,hc,ht,h⟩ := ordinaryCutoffExpansion F
  refine ⟨K,hK₀,hρ,b,hK,hm,hc,ht,fun V => ?_⟩
  obtain ⟨I,z,hz,hχ,hw⟩ := h V
  refine ⟨I,z,hz,hχ,fun u v hu hui huo hv hvi B a hB => ?_⟩
  obtain ⟨c,J,hc₀,hline,hwords⟩ := hw u v hu hui huo hv hvi B a hB
  refine ⟨c,J,hc₀,hline,fun l htc a₀ f hk hs d hT R => ?_⟩
  have he : ordinaryWordOperator V l * B =
      (d * kpTraceLinearSplitScale F 1 α 1) • ordinaryAction (jointPeriodTest hk hs) := by
    rw [hT, kpJointLinearOperator.canonical, mul_smul]
    rfl
  rw [hwords l htc (jointPeriodTest hk hs) _ he R, mul_assoc, jointPeriod_cutoff]

end Langlands.KazhdanPatterson.RankTwoMoments
