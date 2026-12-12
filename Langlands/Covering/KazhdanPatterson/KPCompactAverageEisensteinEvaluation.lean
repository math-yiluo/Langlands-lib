import Langlands.Analysis.LocallyConvexWeakIntegral
import Langlands.Analysis.Meromorphic.CompactRegularizationBound
import Langlands.Covering.CentralCoverCompactKernelAverage
import Langlands.Covering.GenuineBorelCompactIntertwining
import Langlands.Covering.KazhdanPatterson.KPContinuedEisensteinEvaluation
import Langlands.Covering.KazhdanPatterson.KPFixedLevelCompactOrbit

/-! # Compact averages and scalar Eisenstein continuation -/

noncomputable section

open AlgebraicGeometry CategoryTheory Filter MeasureTheory Set TopologicalSpace
open Langlands.Analysis Langlands.Analysis.Meromorphic
open Langlands.Covering Langlands.Covering.CentralCover Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Global Langlands.Global.PrimitiveAdelicHeight
open Langlands.Automorphic.GroupSchemeFunctions (AdelicDifferentialCommutator)
open scoped Manifold Topology CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u w

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ g, kpNumberFieldAdelicProjection D (σ g) = AdelicGL.rational K r g)
  {ε : A →* ℂˣ} {ω : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin r → ℝ}

local notation "E" => D.cocycle.Extension
private local instance : TopologicalSpace E := D.adelicTopology
local notation "p" => kpNumberFieldAdelicProjection D
local notation "𝒮" => kpEisensteinSections D c σ hOpen hπ hA hσ ω
local notation "std" => GroupScheme.MatrixRepresentation.standard (Fin r) (CommRingCat.of K)
local notation "k" => kpSectionGrowthExponent K l

variable
  (B : Subgroup D.cocycle.Extension) [MeasurableSpace B]
  (m : Measure B)

/-- Averaging over a compact subgroup above the standard compact preserves inducing
sections and commutes with continuation. Each regularization of the original section
is locally uniformly bounded in the parameter on every right coset of the subgroup. -/
def KPCompactAverageEisensteinEvaluationStatement [Finite A] [CompactSpace B]
    [BorelSpace B] [IsFiniteMeasure m] : Prop :=
  0 < r → GroupScheme.IsClosedSubgroup std →
  ∀ {d : ℕ} (hsmooth : SmoothOfRelativeDimension d (kpLinearScheme K r).X.hom),
  AdelicDifferentialCommutator K (kpLinearScheme K r) hsmooth →
  (∀ b : B, p b ∈ standardCompact K r) →
  IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
  ∀ (Eis : (Fin r → ℂ) → (E → ℂ) → E → ℂ) (U : Set (Fin r → ℂ)),
    (∀ ν ∈ kpEisensteinConvergenceSet l, ∀ f ∈ 𝒮,
      Eis ν f = kpEisensteinSeries D σ (flatBorelFamily p f ν)) →
    (∀ f ∈ 𝒮, ∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Eis ν f g) U) →
    ∀ f ∈ 𝒮, ∀ a : C(B, ℂ), coverRightCompactKernelAverage B m a f ∈ 𝒮 ∧
      (∀ g, ∀ ν ∈ U, Eis ν (coverRightCompactKernelAverage B m a f) g =
        coverRightCompactKernelAverage B m a (Eis ν f) g) ∧
      ∀ (W : Set (Fin r → ℂ)) (q : (Fin r → ℂ) → ℂ) (G : (Fin r → ℂ) → E → ℂ),
        IsOpen W → ContinuousOn q W →
        (∀ g, DifferentiableOn ℂ (fun ν => G ν g) W) →
        (∀ g, ∀ ν ∈ W ∩ U, q ν * Eis ν f g = G ν g) →
        ∀ g, ∀ x ∈ W, ∃ M : ℝ, ∀ᶠ z in 𝓝 x, ∀ b : B, ‖G z (g * b)‖ ≤ M

set_option maxHeartbeats 1200000 in
theorem kpCompactAverageEisensteinEvaluation [Finite A] [CompactSpace B]
    [BorelSpace B] [IsFiniteMeasure m] :
    KPCompactAverageEisensteinEvaluationStatement D c hOpen hπ hA σ hσ (ε := ε) (ω := ω)
      (l := l) B m := by
  intro hr hstd d hsmooth hcalc hB hω hl Eis U hdom hmer f hf a
  let := D.adelic_isTopologicalGroup hOpen
  obtain ⟨L, hL, v, hv, hjv⟩ :=
    kpFixedLevelCompactOrbit D c hOpen hπ hA σ hσ hr hstd hsmooth hcalc B hω hl f hf
  let π₀ := linearSchemeProjection p
  let 𝔉 := UniformGrowthFrechetSpace hsmooth hcalc std π₀ 1 hr hstd (k : ℝ) L
  let S := kpFixedLevelSectionSpace D c hOpen hπ hA σ hσ ω hsmooth hcalc std hr hstd (k : ℝ) L
  let j := kpFixedLevelSectionSpace.toLinearMap D c hOpen hπ hA σ hσ ω
    hsmooth hcalc std hr hstd (k : ℝ) L
  have hp : IsFiniteCentralCovering π₀ := isFiniteCentralCovering_kpCoverProjection D hOpen hπ
  let : IsTopologicalAddGroup 𝔉 :=
    UniformGrowthFrechetSpace.isTopologicalAddGroup hsmooth hcalc std π₀ 1 hr hstd (k : ℝ) L hp.isCoveringMap
  let : ContinuousSMul ℂ 𝔉 :=
    UniformGrowthFrechetSpace.continuousSMul hsmooth hcalc std π₀ 1 hr hstd (k : ℝ) L hp.isCoveringMap
  let : LocallyConvexSpace ℝ 𝔉 :=
    UniformGrowthFrechetSpace.locallyConvexSpace hsmooth hcalc std π₀ 1 hr hstd (k : ℝ) L hp.isCoveringMap
  let : UniformSpace 𝔉 := IsTopologicalAddGroup.rightUniformSpace 𝔉
  let : IsUniformAddGroup 𝔉 := isUniformAddGroup_of_addCommGroup
  let : CompleteSpace 𝔉 := by
    have hi := UniformGrowthFrechetSpace.isInducing_derivativeCoordinates hsmooth hcalc std π₀ 1
      hr hstd (k : ℝ) L hp.isCoveringMap
    exact (AddMonoidHom.isUniformInducing_of_isInducing hi).completeSpace
      (UniformGrowthFrechetSpace.isClosed_range_derivativeCoordinates hsmooth hcalc std π₀ 1
        hr hstd (k : ℝ) L hp hL).isComplete
  let : CompleteSpace S := (kpFixedLevelSectionSpace.isClosed D c hOpen hπ hA σ hσ ω
    hsmooth hcalc std hr hstd (k : ℝ) L hL).isComplete.completeSpace_coe
  let : IsCompletelyMetrizableSpace S :=
    kpFixedLevelSectionSpace.isCompletelyMetrizableSpace D c hOpen hπ hA σ hσ ω
      hsmooth hcalc std hr hstd (k : ℝ) L hL
  let : BaireSpace S := BaireSpace.of_completelyPseudoMetrizable
  let : MeasurableSpace S := borel S
  let : BorelSpace S := ⟨rfl⟩
  have hj (s : S) : j s ∈ 𝒮 := s.property
  have heval := kpFixedLevelSectionSpace.continuous_eval D c hOpen hπ hA σ hσ ω
    hsmooth hcalc std hr hstd (k : ℝ) L
  let : LocallyConvexSpace ℝ S := LocallyConvexSpace.induced (S.subtype.restrictScalars ℝ)
  let : ContinuousSMul ℂ S := inferInstance
  let : T2Space S := inferInstance
  let : IsUniformAddGroup S := IsUniformAddGroup.comap S.subtype
  obtain ⟨w, hw⟩ := exists_hasWeakIntegral_of_continuous_hasCompactSupport («μ» := m) («E» := ↥S)
    (a.continuous.smul hv) (HasCompactSupport.of_compactSpace _)
  have hwj : j w = coverRightCompactKernelAverage B m a f := by
    funext x
    let ev : S →L[ℂ] ℂ := ⟨(LinearMap.proj x).comp j, heval x⟩
    have he (s : S) : ev s = j s x := rfl
    change ev w = _
    rw [hw.apply ev]
    apply integral_congr_ae
    filter_upwards with b
    change ev (a b • v b) = _
    rw [map_smul, smul_eq_mul, he, show j (v b) = _ from hjv b]
  have hch : (kpEisensteinConvergenceSet l).Nonempty := by
    obtain ⟨z, hz, _⟩ := exists_mem_kpEisensteinConvergenceSet_isKPRegularParameter l 0
    exact ⟨z, hz⟩
  have ht (g : E) (b : B) (ν) (hν : ν ∈ U) : Eis ν (j (v b)) g = Eis ν f (g * b) := by
    refine (hmer _ (hj (v b)) g).eqOn_of_eqOn_open (hmer f hf (g * b))
      (isOpen_kpEisensteinConvergenceSet l) hch ?_ ⟨hν, hν⟩
    intro z hz
    dsimp only
    rw [hdom z hz.1 _ (hj (v b)), hdom z hz.1 f hf, show j (v b) = _ from hjv b,
      flatBorelFamily_comp_right_of_mem_standardCompact p z f (hB b)]
    simp only [kpEisensteinSeries, genuineEisensteinSeries, mul_assoc]
  let T (g : E) := kpContinuedEisensteinEvaluation D c hOpen hπ hA σ hσ hω hl j hj heval
    g (fun s ν => Eis ν (j s) g) (fun s => hmer _ (hj s) g)
    (fun z hz s => congrFun (hdom z hz _ (hj s)) g)
  refine ⟨hwj ▸ hj w, ?_, ?_⟩
  · intro g ν hν
    rw [← hwj, ← (T g).property ⟨ν, hν⟩ w, hw.apply]
    apply integral_congr_ae
    filter_upwards with b
    change (T g).val ⟨ν, hν⟩ (a b • v b) = _
    rw [map_smul, smul_eq_mul, (T g).property, ht g b ν hν]
  · intro W q G hW hq hG heq g x hx
    obtain ⟨M, hM⟩ := exists_locally_uniform_bound_of_meromorphic_evaluations hW hx
      (F := fun s ν => Eis ν (j s) g) (fun s => hmer _ (hj s) g)
      (fun z hz => ⟨(T g).val ⟨z, hz⟩, (T g).property _⟩) hq isCompact_univ hv.continuousOn
      (H := fun b z => G z (g * b)) (fun b _ => hG _)
      (fun b _ z hz => by rw [ht g b z hz.2, heq _ _ hz])
    exact ⟨M, hM.mono fun z hz b => hz b (mem_univ _)⟩

end Langlands.KazhdanPatterson
