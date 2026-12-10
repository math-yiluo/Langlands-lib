import Langlands.Analysis.HolomorphicCayleyHamilton
import Langlands.Analysis.SphericalConvolutionPowers
import Langlands.Representation.Archimedean.CoverMinimalCompressedAction
import Langlands.Representation.Archimedean.CoverMinimalIntegratedConvolution
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Exact smoothing on a finite-dimensional range in the lifted compact picture -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open Langlands.Analysis Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory Set
open scoped CompactlySupported _root_.Topology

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
local notation "J(" a ")" => P.coverMinimalIntegratedAction p hp hP (V := V) μ
  (a : C(E, ℂ)) (CompactlySupportedContinuousMap.hasCompactSupport a)

omit [T2Space E] in
private theorem differentiable_smoothingEndomorphism_apply (v : F) :
    Differentiable ℂ (fun ν => L ν v) :=
  P.differentiable_coverMinimalCompressedAction_apply p hp hP D μ (b : C(E, ℂ))
    b.hasCompactSupport v

variable [FiniteDimensional ℂ
  (LinearMap.range (ContinuousLinearMap.toLinearMap (compactLeftConvolution (E := V) η ψ)))]

omit [T2Space E] in
/-- Invertibility of the compressed operator is an open condition in the
induction parameter. -/
theorem isOpen_coverMinimalSmoothingLocus : IsOpen {ν : P.ComplexDual | IsUnit (L ν)} := by
  have h ν : IsUnit (L ν) ↔ (L ν).charpoly.coeff 0 ≠ 0 := by
    let M : Module.End ℂ F := L ν
    change IsUnit M ↔ M.charpoly.coeff 0 ≠ 0
    have hzero : (0 : Module.End ℂ F) - M = -M :=
      zero_sub M
    have hneg : (-1 : ℂ) • M = -M := neg_one_smul ℂ M
    rw [Polynomial.coeff_zero_eq_eval_zero, LinearMap.eval_charpoly, map_zero, hzero,
      ← hneg, LinearMap.det_smul, mul_ne_zero_iff, LinearMap.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero]
    exact ⟨fun h => ⟨pow_ne_zero _ (by norm_num), h⟩, And.right⟩
  simp_rw [h]
  exact (isOpen_ne (x := (0 : ℂ))).preimage
    ((differentiable_charpoly_coeff_of_apply L
      (differentiable_smoothingEndomorphism_apply P p hp hP μ η ψ b) 0).continuous)

omit [T2Space E] in
/-- The Cayley–Hamilton coefficients of the compressed action are
holomorphic where that action is invertible. -/
theorem differentiableOn_coverMinimalSmoothingCoefficient (j : ℕ) :
    DifferentiableOn ℂ (fun ν => cayleyHamiltonPositivePowerCoefficient (L ν) j)
      {ν : P.ComplexDual | IsUnit (L ν)} :=
  differentiableOn_cayleyHamiltonPositivePowerCoefficient L
    (differentiable_smoothingEndomorphism_apply P p hp hP μ η ψ b) j

omit [T2Space E] [MeasurableMul E] [μ.IsMulLeftInvariant] in
/-- One identity neighborhood suffices for invertibility of the compressed
action on a compact set of parameters, for tests of integral and `L¹` norm one. -/
theorem exists_coverMinimalSmoothingLocus_superset
    (hD : ∀ f, D (D f) = D f) {Q : Set P.ComplexDual} (hQ : IsCompact Q) :
    ∃ S ∈ 𝓝 (1 : E), ∀ b : C_c(E, ℂ), tsupport b ⊆ S →
      (∫ g, b g ∂μ) = 1 → (∫ g, ‖b g‖ ∂μ) = 1 →
      Q ⊆ {ν | IsUnit (P.coverMinimalCompressedAction p hp hP D μ (b : C(E, ℂ))
        b.hasCompactSupport ν).toLinearMap} := by
  obtain ⟨S, hS, hnorm⟩ := P.exists_coverMinimalCompressedAction_near_one p hp hP D μ hD hQ
  refine ⟨S, hS, fun b hb hm hn ν hν => ?_⟩
  have h := hnorm (b : C(E, ℂ)) b.hasCompactSupport hb hm hn ν hν
  let t := P.coverMinimalCompressedAction p hp hP D μ (b : C(E, ℂ)) b.hasCompactSupport ν
  have h' : ‖1 - t‖ < 1 := (norm_sub_rev (1 : F →L[ℂ] F) t).trans_lt h
  let _ : CompleteSpace F := FiniteDimensional.complete ℂ F
  have hsub : (1 : F →L[ℂ] F) - (1 - t) = t := sub_sub_cancel 1 t
  have hu : IsUnit t := by
    simpa only [hsub] using (isUnit_one_sub_of_norm_lt_one (R := F →L[ℂ] F) h')
  exact hu.map ContinuousLinearMap.toLinearMapRingHom

variable [LocallyCompactSpace E] [SecondCountableTopology E]

local notation "Powers" => compactlySupportedMulConvolutionPowers μ B

omit [FiniteDimensional ℂ F] in
private theorem integratedAveragedPower (ν : P.ComplexDual) (v : F) (j : ℕ) :
    J(Powers j) ν v.val = ((L ν ^ (j + 1)) v).val := by
  have hfirst (z : F) : J(B) ν z.val = ((L ν) z).val := by
    have h := P.coverMinimalIntegratedAction_compactAverage p hp hP μ (V := V) ν η ψ b
    exact congrArg (fun M : C(K, V) →L[ℂ] C(K, V) => M z.val) h
  induction j with
  | zero => simpa only [compactlySupportedMulConvolutionPowers, Nat.zero_add, pow_one] using hfirst v
  | succ j ih =>
      have h := P.coverMinimalIntegratedAction_convolution p hp hP μ (V := V) ν B (Powers j)
      calc
        _ = J(B) ν (J(Powers j) ν v.val) :=
          congrArg (fun M : C(K, V) →L[ℂ] C(K, V) => M v.val) h
        _ = _ := by rw [ih, hfirst, pow_succ' (L ν) (j + 1)]; rfl

/-- The Cayley–Hamilton combination of the positive convolution powers of
the compactly averaged test. -/
def coverMinimalSmoothingTest (ν : P.ComplexDual) : C_c(E, ℂ) :=
  ∑ j ∈ Finset.range (Module.finrank ℂ F),
    cayleyHamiltonPositivePowerCoefficient (L ν) j • Powers j

/-- The exact smoothing test fixes every vector in the projection range
at a parameter where the compressed action is invertible. -/
theorem coverMinimalIntegratedAction_smoothingTest_apply (ν : P.ComplexDual)
    (hν : IsUnit (L ν)) (v : F) :
    J(P.coverMinimalSmoothingTest p hp hP μ (V := V) η ψ b ν) ν v.val = v.val := by
  let c := cayleyHamiltonPositivePowerCoefficient (L ν)
  let s := Finset.range (Module.finrank ℂ F)
  let A := P.coverMinimalCompactAction p hp hP (V := V) ν
  have hInt (j : ℕ) : Integrable (fun g => Powers j g • A g v.val) μ :=
    P.integrable_coverMinimalCompactAction_smul p hp hP μ (Powers j : C(E, ℂ))
      (Powers j).hasCompactSupport ν v.val
  have hInt' (j : ℕ) : Integrable (fun g => c j • (Powers j g • A g v.val)) μ :=
    Integrable.smul (c j) (hInt j)
  change (∫ g, (∑ j ∈ s, c j • Powers j) g • A g v.val ∂μ) = v.val
  simp only [CompactlySupportedContinuousMap.sum_apply, CompactlySupportedContinuousMap.smul_apply,
    Finset.sum_smul, smul_assoc]
  rw [integral_finsetSum s (fun j _ => hInt' j)]
  simp only [integral_smul]
  change (∑ j ∈ s, c j • J(Powers j) ν v.val) = v.val
  simp_rw [integratedAveragedPower P p hp hP μ η ψ b ν v]
  have he := sum_cayleyHamiltonPositivePowerCoefficient (L ν) hν
  simpa only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, Module.End.one_apply,
    Submodule.subtype_apply, s, c]
    using congrArg (fun M : Module.End ℂ F => Submodule.subtype F (M v)) he

end Langlands.RealReductive.ParabolicPair
