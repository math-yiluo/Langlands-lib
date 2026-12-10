import Langlands.Analysis.CompactlySupportedTranslateAverage
import Langlands.Analysis.CompactFiniteConvolution
import Langlands.Representation.Archimedean.CoverMinimalIntegratedAction

/-! # Convolution identities for the lifted minimal compact action -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive

open Langlands.Analysis Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory
open scoped CompactlySupported

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (p : E →* G)
  (hp : IsFiniteCentralCover p)

local notation "K" => R.coverMaximalCompact p

include hp in
private theorem integratedConvolutionCompact : CompactSpace K :=
  isCompact_iff_compactSpace.mp (hp.isProperMap.isCompact_preimage R.isCompact_maximalCompact)

variable [T2Space E] [MeasurableSpace E] [BorelSpace E]

/-- Average the left translates of a compactly supported test by the lifted
maximal compact subgroup with a continuous scalar weight. -/
def coverCompactAveragedTest (η : Measure K) [IsFiniteMeasure η]
    (ψ : C(K, ℂ)) (b : C_c(E, ℂ)) : C_c(E, ℂ) :=
  let := integratedConvolutionCompact (R := R) p hp
  let w : C_c(K, ℂ) := ⟨ψ, HasCompactSupport.of_compactSpace _⟩
  let j : C(K, E) := ⟨Subtype.val, continuous_subtype_val⟩
  compactlySupportedLeftTranslateAverage η j w b

namespace ParabolicPair

variable (P : ParabolicPair R) (hP : IsMinimalParabolicPair P)
  [MeasurableMul E] (μ : Measure E) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

local notation "A" => P.coverMinimalCompactAction p hp hP
local notation "I" => P.coverMinimalIntegratedAction p hp hP (V := V) μ

omit [T2Space E] [MeasurableSpace E] [BorelSpace E] [MeasurableMul E] [CompleteSpace V] in
private theorem continuous_integratedConvolutionOrbit (ν : P.ComplexDual) (f : C(K, V)) :
    Continuous (fun g : E => A ν g f) := by
  have h : Continuous (fun g : E => (ν, g, f)) :=
    continuous_const.prodMk (continuous_id.prodMk continuous_const)
  have hA : Continuous (fun x : P.ComplexDual × E × C(K, V) => A x.1 x.2.1 x.2.2) :=
    P.continuous_coverMinimalCompactAction p hp hP
  simpa only [Function.comp_def] using hA.comp h

/-- In the integrated compact action, group convolution corresponds to composition. -/
theorem coverMinimalIntegratedAction_convolution (ν : P.ComplexDual) (a b : C_c(E, ℂ)) :
    let c := compactlySupportedLeftTranslateAverage μ (ContinuousMap.id E) a b
    I (c : C(E, ℂ)) c.hasCompactSupport ν =
      (I (a : C(E, ℂ)) a.hasCompactSupport ν).comp (I (b : C(E, ℂ)) b.hasCompactSupport ν) := by
  let := integratedConvolutionCompact (R := R) p hp
  dsimp only
  let c := compactlySupportedLeftTranslateAverage μ (ContinuousMap.id E) a b
  apply ContinuousLinearMap.ext
  intro f
  change (∫ g, c g • A ν g f ∂μ) =
    ∫ g, a g • A ν g (∫ h, b h • A ν h f ∂μ) ∂μ
  exact integral_compactlySupportedLeftTranslateAverage_smul μ (ContinuousMap.id E) a b μ
    (A ν) (continuous_integratedConvolutionOrbit p hp P hP ν) f

/-- Compact convolution after the integrated action is obtained by averaging the
test over left translates by the lifted maximal compact. -/
theorem coverMinimalIntegratedAction_compactAverage (ν : P.ComplexDual)
    (η : Measure K) [IsFiniteMeasure η] (ψ : C(K, ℂ)) (b : C_c(E, ℂ)) :
    letI : CompactSpace K := integratedConvolutionCompact (R := R) p hp
    let c := coverCompactAveragedTest p hp η ψ b
    I (c : C(E, ℂ)) c.hasCompactSupport ν =
      (compactLeftConvolution η ψ).comp (I (b : C(E, ℂ)) b.hasCompactSupport ν) := by
  let := integratedConvolutionCompact (R := R) p hp
  dsimp only
  let w : C_c(K, ℂ) := ⟨ψ, HasCompactSupport.of_compactSpace _⟩
  let j : C(K, E) := ⟨Subtype.val, continuous_subtype_val⟩
  apply ContinuousLinearMap.ext
  intro f
  let u := I (b : C(E, ℂ)) b.hasCompactSupport ν f
  change (∫ g, compactlySupportedLeftTranslateAverage η j w b g • A ν g f ∂μ) =
    compactLeftConvolution η ψ u
  calc
    _ = ∫ k : K, w k • A ν (j k) u ∂η :=
      integral_compactlySupportedLeftTranslateAverage_smul η j w b μ
        (A ν) (continuous_integratedConvolutionOrbit p hp P hP ν) f
    _ = _ := by
      change (∫ k : K, ψ k • A ν (k : E) u ∂η) = compactLeftConvolution η ψ u
      simp_rw [P.coverMinimalCompactAction_compact p hp hP ν]
      rfl

end ParabolicPair

end Langlands.RealReductive
