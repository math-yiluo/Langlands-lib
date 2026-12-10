import Langlands.Analysis.CompactFiniteConvolution
import Langlands.Representation.Archimedean.CoverMinimalSchwartzSplitAverage

/-! # Supremum-norm holomorphy of split approximate identities -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open Langlands.Analysis Langlands.Archimedean Langlands.LinearLieGroup
  MeasureTheory MeasureTheory.Measure Set
open scoped _root_.Topology

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (p : E →* G)
  (hp : IsFiniteCentralCover p) (hP : IsMinimalParabolicPair P)
  [CompactSpace (R.coverMaximalCompact p)]

local notation "K" => R.coverMaximalCompact p
local notation "H" => P.coverSplitCoordinate p hp hP
local notation "A" => P.coverMinimalCompactAction p hp hP

/-- The parameter-linear logarithm of the split weight on a fixed compact translate. -/
def coverMinimalParameterLogCLM (g : E) : P.ComplexDual →L[ℂ] C(K, ℂ) := by
  have hH : Continuous H :=
    continuous_fst.comp (continuous_snd.comp (P.coverKANHomeomorph p hp hP).symm.continuous)
  let L : P.ComplexDual →ₗ[ℂ] C(K, ℂ) :=
    { toFun := fun ν => ⟨fun k => -ν (H (g⁻¹ * (k : E))),
        ((P.complexDualToRealCLM ν).continuous.comp
          (hH.comp (continuous_const.mul continuous_subtype_val))).neg⟩
      map_add' := fun ν ξ => by ext k; exact neg_add _ _
      map_smul' := fun c ν => by ext k; exact neg_mul_eq_mul_neg _ _ }
  let : FiniteDimensional ℂ P.ComplexDual := (ComplexDual.coordinates P).symm.finiteDimensional
  exact L.toContinuousLinearMap

omit [CompactSpace (R.coverMaximalCompact p)] in
@[simp] theorem coverMinimalParameterLogCLM_apply (g : E) (ν : P.ComplexDual) (k : K) :
    P.coverMinimalParameterLogCLM p hp hP g ν k = -ν (H (g⁻¹ * (k : E))) := rfl

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

omit [CompleteSpace V] in
/-- The compact restriction of a fixed group translate is entire in the parameter
in the supremum topology. -/
theorem differentiable_coverMinimalCompactAction (g : E) (v : C(K, V)) :
    Differentiable ℂ (fun ν => A ν g v) := by
  let L := P.coverMinimalParameterLogCLM p hp hP g
  let ρ := ComplexDual.ofReal (P := P) P.rho
  let z : C(K, V) := ⟨fun k => v (P.coverCompactCoordinate p hp hP (g⁻¹ * (k : E))),
    v.continuous.comp ((P.continuous_coverCompactCoordinate p hp hP).comp
      (continuous_const.mul continuous_subtype_val))⟩
  let W (ν : P.ComplexDual) := NormedSpace.exp (L (ν + ρ))
  have hW : Differentiable ℂ W := by
    intro ν
    have ha : AnalyticAt ℂ (fun ξ : P.ComplexDual => ξ + ρ) ν :=
      analyticAt_id.add analyticAt_const
    have hL : AnalyticAt ℂ (⇑L) (ν + ρ) := L.analyticAt _
    have hLW : AnalyticAt ℂ (fun ξ : P.ComplexDual => L (ξ + ρ)) ν :=
      hL.comp_of_eq ha rfl
    exact ((NormedSpace.exp_analytic (𝕂 := ℂ) (L (ν + ρ))).comp_of_eq hLW rfl).differentiableAt
  let S : C(K, ℂ) →L[ℂ] C(K, V) := LinearMap.mkContinuous
    { toFun := fun w => w • z
      map_add' := fun w w' => by
        ext k
        exact add_smul (w k) (w' k) (z k)
      map_smul' := fun c w => by
        ext k
        exact mul_smul c (w k) (z k) }
    ‖z‖ fun w => by
      change ‖w • z‖ ≤ ‖z‖ * ‖w‖
      apply (ContinuousMap.norm_le _ (by positivity)).2
      intro k
      change ‖w k • z k‖ ≤ ‖z‖ * ‖w‖
      rw [norm_smul, mul_comm]
      exact mul_le_mul (z.norm_coe_le_norm k) (w.norm_coe_le_norm k)
        (norm_nonneg _) (norm_nonneg _)
  have he (ν : P.ComplexDual) : A ν g v = S (W ν) := by
    ext k
    rw [coverMinimalCompactAction_apply, coverMinimalSplitWeight_apply]
    change Complex.exp (-(ν + ρ) (H (g⁻¹ * (k : E)))) • z k =
      W ν k • z k
    have hex : W ν k = Complex.exp (L (ν + ρ) k) := by
      rw [Complex.exp_eq_exp_ℂ]
      exact NormedSpace.map_exp (ContinuousMap.evalAlgHom ℂ ℂ k)
        (continuous_eval_const k) (L (ν + ρ))
    rw [hex]
    rfl
  rw [show (fun ν => A ν g v) = (fun ν => S (W ν)) from funext he]
  exact S.differentiable.comp hW

variable [LocallyCompactSpace (P.coverContractingParabolic p)]
  [MeasurableSpace P.oppositePair.nilradicalLieSpace] [MeasurableSpace (P.CoverCompactQuotient p)]
  [LocallyCompactSpace E] [T2Space E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E] (κ : Measure (R.coverMaximalCompact p)) [IsHaarMeasure κ]
  [Measure.IsInvInvariant κ] {σ : P.coverM p →* (V →L[ℂ] V)}

local notation "a" => fun s : ℝ => P.coverA p (s • P.regularElement)
local notation "c" => P.coverSplitAverageNormalization p hp hP κ
set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- If the induced seed has fixed compact restriction, the split approximate identity
is holomorphic in the operator norm wherever its normalization is holomorphic. -/
theorem differentiableOn_coverSplitApproximateIdentity {U : Set P.ComplexDual}
    (F : ∀ ν : P.ComplexDual, P.inducedSmooth p σ ν)
    (v : C(K, V)) (hv : ∀ ν (k : K), (F ν).val (k : E) = v k)
    (seed : C(K, V)) (N : ℕ) (s : ℝ)
    (hc : DifferentiableOn ℂ
      (fun ν : P.ComplexDual => P.coverSplitAverageNormalization p hp hP κ ν seed N s) U) :
    DifferentiableOn ℂ
      (fun ν : P.ComplexDual => P.coverSplitApproximateIdentity p hp hP κ (F ν) seed N s) U := by
  let w : C(K, V) →L[ℂ] C(K, ℂ) := (innerSL ℂ (seed 1)).compLeftContinuous ℂ K
  let B : C(K, V) →L[ℂ] (C(K, V) →L[ℂ] C(K, V)) :=
    ((ContinuousLinearMap.compL ℂ C(K, V) C(K, ℂ) C(K, V)).flip w).comp
      (compactLeftConvolutionCLM κ).flip
  have hBL : Differentiable ℂ (⇑B) := B.differentiable
  have hA := P.differentiable_coverMinimalCompactAction p hp hP (a s) v
  have hB : Differentiable ℂ (fun ν : P.ComplexDual => B (A ν (a s) v)) :=
    hBL.fun_comp (g := ⇑B) (f := fun ν : P.ComplexDual => A ν (a s) v) hA
  let : IsBoundedSMul ℂ (C(K, V) →L[ℂ] C(K, V)) :=
    IsBoundedSMul.of_norm_smul_le fun (t : ℂ) (L : C(K, V) →L[ℂ] C(K, V)) =>
      ContinuousLinearMap.opNorm_smul_le t L
  have hD : DifferentiableOn ℂ (fun ν => c ν seed N s • B (A ν (a s) v)) U :=
    hc.fun_smul (f := fun ν : P.ComplexDual => B (A ν (a s) v)) hB.differentiableOn
  refine hD.congr fun ν _ => ?_
  ext u x
  change (P.coverOppositeKernelScalar p hp hP κ ν seed N)⁻¹ •
    P.coverNormalizedSplitKernelOperator p hp hP κ (F ν) (seed 1) N s u x =
      c ν seed N s • B (A ν (a s) v) u x
  simp only [coverNormalizedSplitKernelOperator_apply,
    coverNormalizedSplitKernel_eq_integral_translates, B, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
    compactLeftConvolutionCLM_apply, compactLeftConvolution_apply]
  rw [smul_smul, coverSplitAverageNormalization]
  congr 1
  apply integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
  change inner ℂ (seed 1) (u r) • (F ν).val (((r : E) * a s)⁻¹ * (x : E)) =
    inner ℂ (seed 1) (u r) • A ν (a s) v (r⁻¹ * x)
  rw [P.coverMinimalCompactAction_apply_induced p hp hP ν σ (F ν) v (hv ν)]
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, mul_assoc]

end Langlands.RealReductive.ParabolicPair
