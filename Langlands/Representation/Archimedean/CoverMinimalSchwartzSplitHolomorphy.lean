import Langlands.Representation.Archimedean.CoverMinimalSchwartzSmoothing
import Langlands.Representation.Archimedean.CoverMinimalSchwartzSplitAverage
import Langlands.Representation.Archimedean.CoverMinimalSplitCorrections
import Langlands.Representation.Archimedean.CoverSchwartzAverageTestLinear

/-! # Regularity of individual Schwartz corrections -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair.CoverMinimalHolomorphicSplitData

open Langlands.Analysis Langlands.Analysis.Meromorphic Langlands.Archimedean
  MeasureTheory MeasureTheory.Measure Set
open scoped CompactlySupported Manifold _root_.Topology

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (p : E →* G)
  (hp : IsFiniteCentralCover p) (hP : IsMinimalParabolicPair P)
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  (σ : P.coverM p →* (V →L[ℂ] V))
  [LocallyCompactSpace (P.coverContractingParabolic p)]
  [LocallyCompactSpace E] [T2Space E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableMul E]
  [MeasurableSpace (P.CoverCompactQuotient p)] [MeasurableSpace P.oppositePair.nilradicalLieSpace]
  (μ : Measure E) [IsFiniteMeasureOnCompacts μ] [Measure.IsMulLeftInvariant μ]
  [CompactSpace (R.coverMaximalCompact p)] (κ : Measure (R.coverMaximalCompact p))
  [IsHaarMeasure κ] [Measure.IsMulRightInvariant κ]
  {d : ℕ} (b : Module.Basis (Fin d) ℝ R.realKAlgebra)
  {Q : Set P.ComplexDual} (D : P.CoverMinimalHolomorphicSplitData p hp hP σ κ b Q)

local notation "K" => R.coverMaximalCompact p
local notation "X" => InducedFamilyCompactPicture p P σ
local notation "S" => CoverSchwartzSpace R p μ
local notation "ι" => P.compactSmoothToContinuousMap p σ
local notation "J" => inducedFamilyToCompactSmooth p hp P σ
local notation "Res" => residual P p hp hP σ κ b D
local notation "A" => P.coverMinimalSchwartzSplitAverage p hp hP μ κ
local notation "normalize" => fun (s : ℝ) (ν : P.ComplexDual) =>
  P.coverSplitAverageNormalization p hp hP κ ν D.seed D.power s

local instance : SecondCountableTopology K :=
  TopologicalSpace.Subtype.secondCountableTopology (K : Set E)

/-- Lift a compact residual to a Schwartz correction by the normalized split average. -/
def schwartzCorrection (f : P.ComplexDual → S) (ν : P.ComplexDual) (n : ℕ) :
    X →ₗ[ℂ] S :=
  (A ν D.seed D.power (n : ℝ) (f ν)).toLinearMap.comp ((ι).comp ((Res ν n).comp J))

local notation "C" => schwartzCorrection P p hp hP σ μ κ b D

variable [Measure.IsInvInvariant κ]

set_option synthInstance.maxHeartbeats 120000 in
/-- With a finite smoothing combination, a correction is jointly continuous
and weakly holomorphic at fixed input on the common regularity domain. -/
theorem regularity_schwartzCorrection_finset {U : Set P.ComplexDual}
    (hU : U ⊆ interior D.neighborhood) {f : P.ComplexDual → S}
    {I : Type*} (t : Finset I) (a : I → P.ComplexDual → ℂ) (g : I → S)
    (hf : ∀ ν ∈ U, f ν = ∑ j ∈ t, a j ν • g j)
    (ha : ∀ j ∈ t, DifferentiableOn ℂ (a j) U) (n : ℕ) :
    ContinuousOn (fun x : P.ComplexDual × X => C f x.1 n x.2) (U ×ˢ univ) ∧
      ∀ u : X, IsHolomorphicOn 𝓘(ℂ, P.ComplexDual) (fun ν => C f ν n u) U := by
  let r (ν : P.ComplexDual) (u : X) := ι (Res ν n (J u))
  let jn := P.coverSplitAverageTranslate p (n : ℝ)
  let B (i : I) : C(K, V) →L[ℂ] S :=
    (coverSchwartzLeftAverageCLM R p hp μ κ jn (g i)).comp
      ((innerSL ℂ (D.seed 1)).compLeftContinuous ℂ K)
  let c (i : I) (ν : P.ComplexDual) := normalize (n : ℝ) ν * a i ν
  let F (ν : P.ComplexDual) (u : X) := ∑ i ∈ t, c i ν • B i (r ν u)
  have hF (ν : P.ComplexDual) (hν : ν ∈ U) (u : X) : C f ν n u = F ν u := by
    change A ν D.seed D.power (n : ℝ) (f ν) (r ν u) = _
    rw [P.coverMinimalSchwartzSplitAverage_eq_smul_leftAverage, hf ν hν]
    let w := (innerSL ℂ (D.seed 1)).compLeftContinuous ℂ K (r ν u)
    let L := coverSchwartzLeftAverageLinear R p hp μ κ jn w
    change normalize (n : ℝ) ν • L (∑ i ∈ t, a i ν • g i) = _
    simp only [_root_.map_sum, map_smul, Finset.smul_sum, smul_smul]
    rfl
  have hc (i : I) (hi : i ∈ t) : DifferentiableOn ℂ (c i) U :=
    ((D.normalization_holomorphic (n : ℝ)).mono hU).mul (ha i hi)
  have hr : ContinuousOn (fun x : P.ComplexDual × X => r x.1 x.2) (U ×ˢ univ) :=
    (continuousOn_residual P p hp hP σ κ b D n).mono fun _ hx => ⟨hU hx.1, hx.2⟩
  constructor
  · refine (show ContinuousOn (fun x : P.ComplexDual × X => F x.1 x.2) (U ×ˢ univ) from
      continuousOn_finsetSum _ fun i hi => ?_).congr fun x hx => hF x.1 hx.1 x.2
    exact ((hc i hi).continuousOn.comp continuous_fst.continuousOn (fun _ hx => hx.1)).smul
      ((B i).continuous.comp_continuousOn hr)
  · intro u ℓ
    rw [mdifferentiableOn_iff_differentiableOn]
    refine (show DifferentiableOn ℂ (fun ν => ℓ (F ν u)) U from ?_).congr
      fun ν hν => congrArg ℓ (hF ν hν u)
    simp only [F, _root_.map_sum, map_smul]
    exact DifferentiableOn.fun_sum fun i hi => (hc i hi).smul
      ((ℓ.comp (B i)).differentiable.comp_differentiableOn
        ((differentiableOn_residual P p hp hP σ κ b D n (J u)).mono hU))

variable (η : Measure (R.coverMaximalCompact p)) [IsFiniteMeasure η]
  (ψ : C(R.coverMaximalCompact p, ℂ))
  (φ : C_c(E, ℂ)) [FiniteDimensional ℂ
    (LinearMap.range (ContinuousLinearMap.toLinearMap (compactLeftConvolution (E := V) η ψ)))]

local notation "L" => fun ν : P.ComplexDual => ContinuousLinearMap.toLinearMap
  (P.coverMinimalCompressedAction p hp hP (compactLeftConvolution (E := V) η ψ) μ
    (φ : C(E, ℂ)) (CompactlySupportedContinuousMap.hasCompactSupport φ) ν)
local notation "Ω" => interior (CoverMinimalHolomorphicSplitData.neighborhood D) ∩
  Set.ofPred (fun ν : P.ComplexDual => IsUnit (L ν))

/-- The Cayley–Hamilton smoothing test yields regular corrections wherever
the compressed action is invertible within the parameter neighborhood. -/
theorem regularity_schwartzCorrection_smoothingTest
    (hφ : (coverCompactAveragedTest p hp η ψ φ : E → ℂ) ∈ S) (n : ℕ) :
    let f := P.coverMinimalSchwartzSmoothingTest p hp hP μ (V := V) η ψ φ hφ
    ContinuousOn (fun x : P.ComplexDual × X => C f x.1 n x.2) (Ω ×ˢ univ) ∧
      ∀ u : X, IsHolomorphicOn 𝓘(ℂ, P.ComplexDual) (fun ν => C f ν n u) Ω := by
  dsimp only
  exact regularity_schwartzCorrection_finset P p hp hP σ μ κ b D inter_subset_left _ _ _
    (fun ν _ => P.coverMinimalSchwartzSmoothingTest_eq_sum p hp hP μ (V := V) η ψ φ hφ ν)
    (fun i _ =>
      (P.differentiableOn_coverMinimalSmoothingCoefficient p hp hP μ (V := V) η ψ φ i).mono
        inter_subset_right) n

end Langlands.RealReductive.ParabolicPair.CoverMinimalHolomorphicSplitData
