import Langlands.Analysis.ContinuousLinearMapJointEvaluation
import Langlands.Covering.KazhdanPatterson.KPContinuedIntertwiningEvaluation
import Langlands.Covering.KazhdanPatterson.KPFixedLevelSectionSpace
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Joint evaluation of continued intertwining operators at finite level
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Filter MeasureTheory TopologicalSpace
open scoped CategoryTheory.MonObj Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open Langlands.Analysis Langlands.Analysis.Meromorphic
open Langlands.Global Langlands.GeneralLinear Langlands.Covering Langlands.Covering.CentralCover
open Langlands.Covering.GenuineAutomorphic
open Langlands.Automorphic.GroupSchemeFunctions (AdelicDifferentialCommutator)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u w

variable {K : Type u} [Field K] [NumberField K] {r n : ℕ} [NeZero n] {A : Type w}
  [CommGroup A] [Finite A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ g, kpNumberFieldAdelicProjection D (σ g) = AdelicGL.rational K r g)
  {ε : A →* ℂˣ} {ω : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin r → ℝ}
  (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
  (haar : @Measure (Adeles K) (borel (Adeles K))) (hhaar : IsCovolumeOneAdeleHaar haar)

local notation "E" => D.cocycle.Extension
private local instance : TopologicalSpace E := D.adelicTopology
local notation "p" => kpNumberFieldAdelicProjection D
local notation "𝒮" => kpEisensteinSections D c σ hOpen hπ hA hσ ω

variable {d N : ℕ} (hsmooth : SmoothOfRelativeDimension d (kpLinearScheme K r).X.hom)
  (hcalc : AdelicDifferentialCommutator K (kpLinearScheme K r) hsmooth)
  (ρ : GroupScheme.MatrixRepresentation (kpLinearScheme K r) (Fin N))
  (hN : 0 < N) (hρ : GroupScheme.IsClosedSubgroup ρ) (R : ℝ)
  (L : Subgroup D.cocycle.Extension)

local notation "π₀" => linearSchemeProjection p
local notation "𝔉" => UniformGrowthFrechetSpace hsmooth hcalc ρ π₀ 1 hN hρ R L
local notation "𝒱" => kpFixedLevelSectionSpace D c hOpen hπ hA σ hσ ω hsmooth hcalc ρ hN hρ R L
local notation "j" => kpFixedLevelSectionSpace.toLinearMap D c hOpen hπ hA σ hσ ω
  hsmooth hcalc ρ hN hρ R L

variable (hL : IsFiniteLevelSubgroup (linearSchemeProjection (kpNumberFieldAdelicProjection D)) L)
  (w : Equiv.Perm (Fin r))
  (M : (D.cocycle.Extension → ℂ) → (Fin r → ℂ) → D.cocycle.Extension → ℂ)
  {U : Set (Fin r → ℂ)}
  (hM : ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω, ∀ g,
    IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => M f ν g) U)
  (hMc : ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
    IsKPIntertwiningContinuation (kpNumberFieldAdelicProjection D)
    (borelIntertwiningIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) haar w) w f (M f))

include hω hl hhaar hL hM hMc

/-- At a fixed output point, continued intertwining is jointly continuous in the
holomorphy parameter and the fixed-level section with its derivative topology. -/
def kpFixedLevelIntertwiningJointEvaluation (g : E) : C(U × 𝒱, ℂ) := by
  have hp := (isFiniteCentralCovering_kpCoverProjection D hOpen hπ).isCoveringMap
  letI : IsTopologicalAddGroup 𝔉 :=
    UniformGrowthFrechetSpace.isTopologicalAddGroup hsmooth hcalc ρ π₀ 1 hN hρ R L hp
  letI : ContinuousSMul ℂ 𝔉 :=
    UniformGrowthFrechetSpace.continuousSMul hsmooth hcalc ρ π₀ 1 hN hρ R L hp
  letI : IsCompletelyMetrizableSpace 𝒱 :=
    kpFixedLevelSectionSpace.isCompletelyMetrizableSpace D c hOpen hπ hA σ hσ ω
      hsmooth hcalc ρ hN hρ R L hL
  letI : UniformSpace 𝒱 := IsTopologicalAddGroup.rightUniformSpace 𝒱
  letI : IsUniformAddGroup 𝒱 := isUniformAddGroup_of_addCommGroup
  letI : SequentialSpace 𝒱 := inferInstance
  letI : BaireSpace 𝒱 := BaireSpace.of_completelyPseudoMetrizable
  letI : MeasurableSpace 𝒱 := borel 𝒱
  letI : BorelSpace 𝒱 := ⟨rfl⟩
  have hj (v : 𝒱) : j v ∈ 𝒮 := v.property
  have hU : IsOpen U := (hM (j 0) (hj 0) g).1
  letI : LocallyCompactSpace U := hU.locallyCompactSpace
  let F := kpContinuedIntertwiningEvaluation D c hOpen hπ hA σ hσ haar hhaar hω hl j hj
    (kpFixedLevelSectionSpace.continuous_eval D c hOpen hπ hA σ hσ ω hsmooth hcalc ρ hN hρ R L)
    w g (fun v => M (j v)) (fun v => hM (j v) (hj v)) (fun v => hMc (j v) (hj v))
  have hF (v : 𝒱) : Continuous (fun z : U => F.val z v) := by
    simp only [F.property]
    exact ((isMeromorphicOn_iff.mp (hM (j v) (hj v) g)).2.2.1.continuousOn).domRestrict
  exact ⟨fun q => M (j q.2) q.1 g, by
    simpa only [F.property] using continuous_jointEvaluation F.val hF⟩

theorem kpFixedLevelIntertwiningJointEvaluation_apply (g : E) (q : U × 𝒱) :
    kpFixedLevelIntertwiningJointEvaluation D c hOpen hπ hA σ hσ hω hl haar hhaar
      hsmooth hcalc ρ hN hρ R L hL w M hM hMc g q = M (j q.2) q.1 g :=
  rfl

end Langlands.KazhdanPatterson
