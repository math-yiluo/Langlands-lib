import Langlands.Analysis.CompactlySupportedTranslateAverage
import Langlands.Representation.Archimedean.CoverMinimalSchwartzIntegratedAction
import Langlands.Representation.Archimedean.CoverSchwartzLeftAverage
import Langlands.Representation.Archimedean.CoverSplitApproximateIdentity

/-! # Schwartz test for the normalized compact split kernel -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open Function Langlands.Analysis Langlands.Archimedean Langlands.LinearLieGroup
  MeasureTheory MeasureTheory.Measure
open scoped CompactlySupported

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (p : E →* G)
  (hp : IsFiniteCentralCover p) (hP : IsMinimalParabolicPair P)

local notation "K" => R.coverMaximalCompact p
local notation "a" => fun s : ℝ => P.coverA p (s • P.regularElement)

/-- The compact family of group elements translating the smoothing test. -/
def coverSplitAverageTranslate (s : ℝ) : C(K, E) :=
  ⟨fun k => (k : E) * a s, continuous_subtype_val.mul continuous_const⟩

variable [CompactSpace (R.coverMaximalCompact p)]
  [LocallyCompactSpace (P.coverContractingParabolic p)]
  [LocallyCompactSpace E] [T2Space E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableMul E]
  [MeasurableSpace (P.CoverCompactQuotient p)] [MeasurableSpace P.oppositePair.nilradicalLieSpace]
  (μ : Measure E) [IsFiniteMeasureOnCompacts μ] [Measure.IsMulLeftInvariant μ]
  (κ : Measure (R.coverMaximalCompact p)) [IsHaarMeasure κ]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

local notation "S" => CoverSchwartzSpace R p μ
local notation "π" => P.coverMinimalCompactAction p hp hP
local notation "I" => P.coverMinimalSchwartzIntegratedAction p hp hP μ

local instance : SecondCountableTopology K :=
  TopologicalSpace.Subtype.secondCountableTopology (K : Set E)

/-- The joint normalization from the opposite chart and the compact
Schur average. -/
def coverSplitAverageNormalization (ν : P.ComplexDual) (seed : C(K, V)) (N : ℕ) (s : ℝ) : ℂ :=
  (P.coverOppositeKernelScalar p hp hP κ ν seed N)⁻¹ *
    (((P.coverOppositePowerMass p hp hP κ N : ℝ) : ℂ)⁻¹ *
      (P.coverSplitMatrixCoefficientScale p hp ν s)⁻¹)

/-- Average the split translates of a Schwartz test with the compact
coefficient of the input section, including the split kernel normalization. -/
def coverMinimalSchwartzSplitAverage (ν : P.ComplexDual) (seed : C(K, V))
    (N : ℕ) (s : ℝ) (f : S) : C(K, V) →L[ℂ] S :=
  (coverSchwartzLeftAverageCLM R p hp μ κ (P.coverSplitAverageTranslate p s) f).comp
    ((P.coverSplitAverageNormalization p hp hP κ ν seed N s •
      innerSL ℂ (seed 1)).compLeftContinuous ℂ K)

theorem coverMinimalSchwartzSplitAverage_eq_smul_leftAverage (ν : P.ComplexDual)
    (seed : C(K, V)) (N : ℕ) (s : ℝ) (f : S) (u : C(K, V)) :
    P.coverMinimalSchwartzSplitAverage p hp hP μ κ ν seed N s f u =
      P.coverSplitAverageNormalization p hp hP κ ν seed N s •
        coverSchwartzLeftAverage R p hp μ κ (P.coverSplitAverageTranslate p s)
          ((innerSL ℂ (seed 1)).compLeftContinuous ℂ K u) f := by
  let c := P.coverSplitAverageNormalization p hp hP κ ν seed N s
  let j := P.coverSplitAverageTranslate p s
  let w := (innerSL ℂ (seed 1)).compLeftContinuous ℂ K u
  change coverSchwartzLeftAverageCLM R p hp μ κ j f (c • w) = _
  rw [map_smul, coverSchwartzLeftAverageCLM_apply]

variable [CompleteSpace V] [Measure.IsInvInvariant κ]

/-- If the original compactly supported test fixes the restriction of an
induced section, the integrated split average realizes the compact split kernel. -/
theorem coverMinimalSchwartzSplitAverage_integrated {ν : P.ComplexDual}
    {σ : P.coverM p →* (V →L[ℂ] V)} (F : P.inducedSmooth p σ ν)
    (v : C(K, V)) (hv : ∀ k : K, F.val k = v k)
    (f : S) (b : C_c(E, ℂ)) (hb : f.val = (b : E → ℂ)) (hfix : I ν v f = v)
    (seed : C(K, V)) (N : ℕ) (s : ℝ) (u : C(K, V)) :
    I ν v (P.coverMinimalSchwartzSplitAverage p hp hP μ κ ν seed N s f u) =
      P.coverSplitApproximateIdentity p hp hP κ F seed N s u := by
  let j := P.coverSplitAverageTranslate p s
  let w₀ : C(K, ℂ) := (innerSL ℂ (seed 1)).compLeftContinuous ℂ K u
  let w : C_c(K, ℂ) := ⟨w₀, HasCompactSupport.of_compactSpace _⟩
  let c := P.coverSplitAverageNormalization p hp hP κ ν seed N s
  have hπ (z : C(K, V)) : Continuous (fun g : E => π ν g z) := by
    have h : Continuous (fun g : E => (ν, g, z)) :=
      continuous_const.prodMk (continuous_id.prodMk continuous_const)
    simpa only [Function.comp_def] using (P.continuous_coverMinimalCompactAction p hp hP).comp h
  have he (g : E) : (coverSchwartzLeftAverage R p hp μ κ j w₀ f).val g =
      compactlySupportedLeftTranslateAverage κ j w b g := by
    change (∫ k, w₀ k * f.val ((j k)⁻¹ * g) ∂κ) = _
    rw [hb]
    rfl
  have hbfix : (∫ g, b g • π ν g v ∂μ) = v := by
    rw [coverMinimalSchwartzIntegratedAction_apply, hb] at hfix
    exact hfix
  calc
    _ = c • ∫ g, compactlySupportedLeftTranslateAverage κ j w b g • π ν g v ∂μ := by
      rw [coverMinimalSchwartzSplitAverage_eq_smul_leftAverage, map_smul,
        coverMinimalSchwartzIntegratedAction_apply]
      apply congrArg (fun z : C(K, V) => c • z)
      exact integral_congr_ae (Filter.Eventually.of_forall fun g =>
        congrArg (fun α : ℂ => α • π ν g v) (he g))
    _ = c • ∫ r, w r • π ν (j r) v ∂κ := by
      rw [integral_compactlySupportedLeftTranslateAverage_smul κ j w b μ (π ν) hπ v, hbfix]
    _ = _ := by
      ext k
      have hcont : Continuous (fun r : K => w r • π ν (j r) v) :=
        w.continuous.smul ((hπ v).comp j.continuous)
      have hi := hcont.integrable_of_hasCompactSupport (μ := κ) (HasCompactSupport.of_compactSpace _)
      have hEval : (∫ r : K, w r • π ν (j r) v ∂κ) k =
          ∫ r : K, w r • π ν (j r) v k ∂κ :=
        ((ContinuousMap.evalCLM ℂ (M := V) k).integral_comp_comm hi).symm
      rw [ContinuousMap.smul_apply, hEval]
      simp only [coverSplitApproximateIdentity, _root_.smul_apply,
        ContinuousMap.smul_apply, coverNormalizedSplitKernelOperator_apply,
        coverNormalizedSplitKernel_eq_integral_translates, smul_smul]
      apply congrArg (fun z : V => c • z)
      apply integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
      change inner ℂ (seed 1) (u r) • π ν ((r : E) * a s) v k =
        inner ℂ (seed 1) (u r) • F.val ((((r : E) * a s)⁻¹) * (k : E))
      rw [P.coverMinimalCompactAction_apply_induced p hp hP ν σ F v hv]

end Langlands.RealReductive.ParabolicPair
