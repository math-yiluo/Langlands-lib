import Langlands.Covering.KazhdanPatterson.KPJointOrdinaryPresentation
import Langlands.Covering.KazhdanPatterson.KPJointSpectralAsymptotic
import Langlands.Covering.KazhdanPatterson.KPRankTwoJointPeriodCutoff
import Langlands.Covering.KazhdanPatterson.KPRankTwoSplitCutoffFibre

/-! # Mixed-word asymptotics of the ordinary periods -/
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

/-- The ordinary geometric expression with one common normalization and the
residue cardinality scale of each word. The split average acts at infinity. -/
def ordinaryJointPeriod (C : ℝ → Set (LeftQuotient Δ)) (a : A) (f : P) (d : ℂ)
    (R : ℝ) (l : Words) : ℂ :=
  (jointMomentScale V l * d) * ∫ q in C R, twistedKernelDiagonal Δ θ (fun _ h => h)
    (kpJointLinearTest (kpJointSplitSource α a) (kpJointWordLinear (tameLetters l) f)) q
      ∂ordinaryPeriodMeasure F 1

/-- Ordinary discrete trace after applying the indicated mixed word. -/
def ordinaryJointDiscrete (B : L₂ →L[ℂ] L₂) (l : Words) : ℂ :=
  operatorTrace (ordinaryDiscrete (K := F) (ordinaryWordOperator V l * B))
variable [T2Space (AdelicGL F 2)]
  [MeasurableSpace (AdelicGL.determinantNormOne F (1+1))]
  [BorelSpace (AdelicGL.determinantNormOne F (1+1))]
  [LocallyCompactSpace (AdelicGL.determinantNormOne F (1+1))]
  [SecondCountableTopology (AdelicGL.determinantNormOne F (1+1))]

variable (F) in
/-- A single translated height cutoff suffices for all ordinary presentations
whose initial operator is trace class on the discrete spectrum. -/
theorem exists_ordinaryJointAsymptotic [(δ₀).IsHaarMeasure] :
    ∃ (K : Subgroup H) (hK : IsIwasawaCompact (Standard.parabolicHom ι₀ ν₀ ∅) K)
      (hρ : Function.Bijective (restrictToTorus F ι₀ ν₀ ∅)) (b : InfiniteAdelicGroupPoints F G),
      IsMaximalCompactSubgroup F G K ∧
      let C := splitQuotientCutoff F hK hρ (ofInfinite F G b)
      ∀ (V : Finset (FinitePlace F)) (a : A) (f : P) (d : ℂ) (B : L₂ →L[ℂ] L₂),
        kpJointOrdinaryPresentation V α (δ₀) a f d B → IsTraceClass (ordinaryDiscrete (K := F) B) →
        SpectralAsymptotic V (ordinaryJointDiscrete V B) (ordinaryJointPeriod α V C a f d) := by
  obtain ⟨K,hK,hρ,b,hmax,hm,hc,ht,hw⟩ := ordinaryJointCutoffExpansion F α
  refine ⟨K,hK,hρ,b,hmax,fun V a f d B hB htc => ?_⟩
  obtain ⟨I,z,hz,hχ,h⟩ := hw V
  obtain ⟨⟨u,v,r,hu,hui,huo,hv,hvi,hr⟩,hword⟩ := hB
  obtain ⟨c,J,hc',hj,he⟩ := h u v hu hui huo hv hvi B r hr
  let D := fun R l => ordinaryCutoffTrace (K := F) (ordinaryWordOperator V l * B) (hm R)
  refine SpectralAsymptotic.of_expansion (D := D) ?_ hj hz hχ hc' ?_
  · intro l
    exact ordinaryCutoffTrace_tendsto (K := F) _ (discrete_word_traceClass B htc l) hm ht
  · intro l R
    obtain ⟨hk,hs,hop⟩ := hword l
    exact he l (discrete_word_traceClass B htc l) a (kpJointWordLinear (tameLetters l) f)
      hk hs (jointMomentScale V l * d) hop R

end Langlands.KazhdanPatterson.RankTwoMoments
