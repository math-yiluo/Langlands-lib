import Langlands.Analysis.Meromorphic.AnalyticSystems
import Langlands.Representation.Archimedean.CoverLocalTestAveraging
import Langlands.Representation.Archimedean.CoverMinimalSmoothingTest
import Langlands.Representation.Archimedean.CoverNormalizedBump
import Langlands.Representation.Archimedean.CoverSchwartzSeminormTopology

/-! # Holomorphic Schwartz smoothing on the finite convolution range -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open Langlands.Analysis Langlands.Analysis.Meromorphic Langlands.Archimedean
  Langlands.LinearLieGroup MeasureTheory Set
open scoped CompactlySupported Manifold _root_.Topology

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (p : E →* G)
  (hp : IsFiniteCentralCover p) (hP : IsMinimalParabolicPair P)
  [T2Space E] [MeasurableSpace E] [BorelSpace E] [MeasurableMul E]
  (μ : Measure E) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]

local notation "K" => R.coverMaximalCompact p

variable [CompactSpace (R.coverMaximalCompact p)]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  (η : Measure (R.coverMaximalCompact p)) [IsFiniteMeasure η] (ψ : C(R.coverMaximalCompact p, ℂ))

local notation "D" => compactLeftConvolution (E := V) η ψ
local notation "F" => LinearMap.range (ContinuousLinearMap.toLinearMap D)

variable (b : C_c(E, ℂ))

local notation "T" => P.coverMinimalCompressedAction p hp hP D μ (b : C(E, ℂ)) b.hasCompactSupport
local notation "L" => (fun ν : P.ComplexDual => ContinuousLinearMap.toLinearMap (T ν))
local notation "B" => coverCompactAveragedTest p hp η ψ b
local notation "S" => CoverSchwartzSpace R p μ

variable [LocallyCompactSpace E] [SecondCountableTopology E]

local notation "Powers" => compactlySupportedMulConvolutionPowers μ B

omit [CompactSpace (R.coverMaximalCompact p)] in
private theorem averagedPower_mem_coverSchwartz (hB : (B : E → ℂ) ∈ S) (j : ℕ) :
    (Powers j : E → ℂ) ∈ S := by
  induction j with
  | zero => exact hB
  | succ j ih =>
      exact R.compactTestConvolution_mem_coverSchwartz p hp μ B (Powers j) hB ih

/-- The \((j + 1)\)-st convolution power of the compactly averaged
smoothing test, viewed in the cover Schwartz space. -/
def coverMinimalSchwartzSmoothingPower (hB : (B : E → ℂ) ∈ S) (j : ℕ) : S :=
  ⟨Powers j, averagedPower_mem_coverSchwartz p hp μ η ψ b hB j⟩

theorem hasCompactSupport_coverMinimalSchwartzSmoothingPower
    (hB : (B : E → ℂ) ∈ S) (j : ℕ) :
    HasCompactSupport (coverMinimalSchwartzSmoothingPower p hp μ η ψ b hB j).val :=
  (Powers j).hasCompactSupport

variable [FiniteDimensional ℂ
  (LinearMap.range (ContinuousLinearMap.toLinearMap (compactLeftConvolution (E := V) η ψ)))]

local notation "Pw" => coverMinimalSchwartzSmoothingPower p hp μ η ψ b
local notation "d" => Module.finrank ℂ F

/-- The Cayley–Hamilton smoothing test as a value of the cover Schwartz space. -/
def coverMinimalSchwartzSmoothingTest (hB : (B : E → ℂ) ∈ S) (ν : P.ComplexDual) : S :=
  ∑ j ∈ Finset.range d, cayleyHamiltonPositivePowerCoefficient (L ν) j • Pw hB j

theorem coverMinimalSchwartzSmoothingTest_eq_sum
    (hB : (B : E → ℂ) ∈ S) (ν : P.ComplexDual) :
    P.coverMinimalSchwartzSmoothingTest p hp hP μ (V := V) η ψ b hB ν =
      ∑ j ∈ Finset.range d, cayleyHamiltonPositivePowerCoefficient (L ν) j • Pw hB j :=
  rfl

/-- The Schwartz-valued smoothing test has the same underlying function as
the compactly supported Cayley–Hamilton test. -/
theorem coe_coverMinimalSchwartzSmoothingTest (hB : (B : E → ℂ) ∈ S) (ν : P.ComplexDual) :
    (P.coverMinimalSchwartzSmoothingTest p hp hP μ (V := V) η ψ b hB ν : E → ℂ) =
      (P.coverMinimalSmoothingTest p hp hP μ (V := V) η ψ b ν : E → ℂ) := by
  funext g
  simp only [coverMinimalSchwartzSmoothingTest, coverMinimalSmoothingTest, Submodule.coe_sum,
    Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    CompactlySupportedContinuousMap.sum_apply, CompactlySupportedContinuousMap.smul_apply]
  rfl

/-- The Schwartz-valued smoothing test is weakly holomorphic on the
invertibility locus of the compressed action. -/
theorem isHolomorphicOn_coverMinimalSchwartzSmoothingTest (hB : (B : E → ℂ) ∈ S) :
    IsHolomorphicOn 𝓘(ℂ, P.ComplexDual)
      (P.coverMinimalSchwartzSmoothingTest p hp hP μ (V := V) η ψ b hB)
      {ν : P.ComplexDual | IsUnit (L ν)} := by
  intro ℓ
  rw [mdifferentiableOn_iff_differentiableOn]
  simp only [coverMinimalSchwartzSmoothingTest, map_sum, map_smul]
  exact DifferentiableOn.fun_sum fun j _ =>
    (P.differentiableOn_coverMinimalSmoothingCoefficient p hp hP μ η ψ b j).smul
      (differentiableOn_const _)

/-- The finite smoothing combination is continuous for the weighted
mixed-derivative topology on the invertibility locus. -/
theorem continuousOn_coverMinimalSchwartzSmoothingTest (hB : (B : E → ℂ) ∈ S) :
    ContinuousOn (P.coverMinimalSchwartzSmoothingTest p hp hP μ (V := V) η ψ b hB)
      {ν : P.ComplexDual | IsUnit (L ν)} := by
  unfold coverMinimalSchwartzSmoothingTest
  exact continuousOn_finsetSum _ fun j _ =>
    (P.differentiableOn_coverMinimalSmoothingCoefficient p hp hP μ η ψ b j).continuousOn.smul
      continuousOn_const

/-- The Schwartz smoothing test fixes the compact restriction of a smooth
induced section in the convolution range, by absolutely convergent integrals. -/
theorem coverMinimalSchwartzSmoothingTest_integrated_induced (hB : (B : E → ℂ) ∈ S)
    (ν : P.ComplexDual) (hν : IsUnit (L ν)) (v : F)
    (σ : P.coverM p →* (V →L[ℂ] V)) (ξ : P.inducedSmooth p σ ν)
    (hξ : ∀ k : K, ξ.val k = v.val k) (k : K) :
    let f := P.coverMinimalSchwartzSmoothingTest p hp hP μ (V := V) η ψ b hB ν
    Integrable (fun g : E => f.val g • ξ.val (g⁻¹ * k)) μ ∧
      (∫ g : E, f.val g • ξ.val (g⁻¹ * k) ∂μ) = ξ.val k := by
  let c := P.coverMinimalSmoothingTest p hp hP μ (V := V) η ψ b ν
  let A := P.coverMinimalCompactAction p hp hP (V := V) ν
  have hcoe := P.coe_coverMinimalSchwartzSmoothingTest p hp hP μ (V := V) η ψ b hB ν
  change ((P.coverMinimalSchwartzSmoothingTest p hp hP μ (V := V) η ψ b hB ν).val : E → ℂ) =
    c at hcoe
  have hact (g : E) : ξ.val (g⁻¹ * k) = A g v.val k :=
    (P.coverMinimalCompactAction_apply_induced p hp hP ν σ ξ v.val hξ g k).symm
  dsimp only
  simp_rw [hcoe, hact]
  refine ⟨?_, ?_⟩
  · have hi := P.integrable_coverMinimalCompactAction_smul p hp hP μ
      (c : C(E, ℂ)) c.hasCompactSupport ν v.val
    exact (ContinuousMap.evalCLM ℂ (M := V) k).integrable_comp hi
  · calc
      _ = P.coverMinimalIntegratedAction p hp hP μ
          (c : C(E, ℂ)) c.hasCompactSupport ν v.val k :=
        (P.coverMinimalIntegratedAction_apply p hp hP μ
          (c : C(E, ℂ)) c.hasCompactSupport ν v.val k).symm
      _ = v.val k := congrArg (fun u : C(K, V) => u k)
        (P.coverMinimalIntegratedAction_smoothingTest_apply p hp hP μ η ψ b ν hν v)
      _ = ξ.val k := (hξ k).symm

omit [MeasurableMul E] [μ.IsMulLeftInvariant] [LocallyCompactSpace E] [SecondCountableTopology E] in
/-- There is a compactly supported test with Schwartz compact average whose
compressed action is invertible throughout the given compact set. -/
theorem exists_coverMinimalSchwartzSmoothingBump [Measure.IsOpenPosMeasure μ]
    (hD : ∀ f, D (D f) = D f) {Q : Set P.ComplexDual} (hQ : IsCompact Q) :
    ∃ b : C_c(E, ℂ),
      (coverCompactAveragedTest p hp η ψ b : E → ℂ) ∈ S ∧
      Q ⊆ {ν | IsUnit (P.coverMinimalCompressedAction p hp hP D μ
        (b : C(E, ℂ)) b.hasCompactSupport ν).toLinearMap} := by
  obtain ⟨N, hN, hN'⟩ := P.exists_coverMinimalSmoothingLocus_superset p hp hP μ η ψ hD hQ
  obtain ⟨v, hvc, hvN, _, hvI, hvL, U, C, f, hU, hC, hCU, hs, hf, he⟩ :=
    R.exists_normalized_coverSchwartz_local_bump p hp μ hN
  let b : C_c(E, ℂ) := ⟨v, hvc⟩
  let j : C(K, E) := ⟨Subtype.val, continuous_subtype_val⟩
  let w : C_c(K, ℂ) := ⟨ψ, HasCompactSupport.of_compactSpace _⟩
  refine ⟨b, ?_, hN' b hvN hvI hvL⟩
  exact (R.coverSchwartzLocalTestAverage p hp j η μ w b he hU hC hCU hs hf).property

end Langlands.RealReductive.ParabolicPair
