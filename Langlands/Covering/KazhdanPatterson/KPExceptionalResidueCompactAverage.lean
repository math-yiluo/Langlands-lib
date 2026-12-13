import Langlands.Covering.KazhdanPatterson.KPCompactAverageEisensteinEvaluation
import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueLimit
import Mathlib.Analysis.LocallyConvex.Barrelled

/-! # Compact averaging of the exceptional residue -/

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

/-- The residue limit commutes with compact averaging, and the residue is
continuous along each right coset of the compact subgroup. -/
def KPExceptionalResidueCompactAverage [Finite A] [CompactSpace B]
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
    ∀ Λ : Fin r → Fin r → ℂ → ℂ, (∀ i j : Fin r, i < j → MeromorphicOn (Λ i j) univ) →
    ∀ θ : (E → ℂ) → E → ℂ, IsKPExceptionalResidue D 𝒮 Λ Eis U θ →
    ∀ f ∈ 𝒮, ∀ a : C(B, ℂ), coverRightCompactKernelAverage B m a f ∈ 𝒮 ∧
      (∀ g : E, Continuous (fun b : B => θ f (g * b))) ∧
      θ (coverRightCompactKernelAverage B m a f) = coverRightCompactKernelAverage B m a (θ f)

set_option maxHeartbeats 1800000 in
theorem kpExceptionalResidueCompactAverage [Finite A] [CompactSpace B]
    [BorelSpace B] [IsFiniteMeasure m] :
    KPExceptionalResidueCompactAverage D c hOpen hπ hA σ hσ (ε := ε) (ω := ω)
      (l := l) B m := by
  intro hr hstd d hsmooth hcalc hB hω hl Eis U hdom hmer Λ hΛ θ hθ f hf a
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
  let V : Set (Fin r → ℂ) := {ν | ν ∈ U ∧
    ∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (n * (ν i - ν j))}
  let N (ν : Fin r → ℂ) :=
    (∏ q ∈ Finset.univ.filter (fun q : Fin r × Fin r => q.1 < q.2),
      Λ q.1 q.2 (n * (ν q.1 - ν q.2)))⁻¹
  have : NeBot (𝓝[V] 0) := neBot_nhdsWithin_kpExceptionalResidueDomain n hΛ (hmer f hf 1).2.1
  classical
  let R (g : E) (ν : Fin r → ℂ) : S →L[ℂ] ℂ :=
    if h : ν ∈ U then N ν • (T g).val ⟨ν, h⟩ else 0
  have hR (g : E) : Tendsto (fun ν (s : S) => R g ν s) (𝓝[V] 0) (𝓝 (fun s => θ (j s) g)) := by
    apply tendsto_pi_nhds.mpr
    intro s
    refine (hθ _ (hj s) g).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ν hν
    simp only [R, dite_eq_left hν.1, smul_apply, smul_eq_mul]
    rfl
  let L (g : E) : S →L[ℂ] ℂ := continuousLinearMapOfTendsto (R g) (hR g)
  have he (g : E) (s : S) : L g s = θ (j s) g := rfl
  have htrans (g : E) (b : B) : L g (v b) = θ f (g * b) := by
    rw [he]
    refine tendsto_nhds_unique (hθ _ (hj (v b)) g) ((hθ f hf (g * b)).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with ν hν
    rw [ht g b ν hν.1]
  refine ⟨hwj ▸ hj w, fun g => ?_, ?_⟩
  · simp_rw [← htrans]
    exact (L g).continuous.comp hv
  · funext g
    rw [← hwj, ← he, hw.apply]
    apply integral_congr_ae
    filter_upwards with b
    change L g (a b • v b) = _
    rw [map_smul, smul_eq_mul, htrans]

end Langlands.KazhdanPatterson
