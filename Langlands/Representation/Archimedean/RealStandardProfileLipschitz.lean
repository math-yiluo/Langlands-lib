import Langlands.Representation.Archimedean.OrthogonalLocalLogarithm
import Langlands.Representation.Archimedean.RealStandardCompactOrbitSynthesis

/-! # Matrix Lipschitz control by skew derivatives of real standard vectors -/

noncomputable section

open Langlands.GeneralLinear Langlands.LocalFactor.Archimedean
open scoped Matrix Matrix.Norms.Operator TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "O" n:max => Matrix.unitaryGroup (Fin n) ℝ
local notation "M" n:max => Matrix (Fin n) (Fin n) ℝ
local notation "V" n:max ds:max => kFiniteFunctions (realStandardModule n ds) (unitaryCompact ℝ n)

variable {n : ℕ}

/-- The action of a real matrix on the algebraic real standard module, linear in the matrix. -/
def realStandardDirection (ds : List RealBlock) : M n →ₗ[ℝ] Module.End ℂ (V n ds) where
  toFun X := realStandardLie n ds ((1 : ℂ) ⊗ₜ[ℝ] X)
  map_add' X Y := by rw [TensorProduct.tmul_add, map_add]
  map_smul' c X := by
    rw [TensorProduct.tmul_smul]
    exact (realStandardLie n ds).toLinearMap.map_smul_of_tower c _

@[simp]
theorem realStandardDirection_apply (ds : List RealBlock) (X : M n) :
    realStandardDirection ds X = realStandardLie n ds ((1 : ℂ) ⊗ₜ[ℝ] X) := rfl

theorem compactFiniteProfile_realStandardRep (ds : List RealBlock) (x k : O n) (v : V n ds) :
    compactFiniteProfile ds (realStandardRep n ds k v) x = compactFiniteProfile ds v (x * k) := by
  rw [compactFiniteProfile_apply, compactFiniteProfile_apply, realStandardRep_apply_coe, map_mul]
  rfl

theorem hasDerivAt_compactFiniteProfile_expCurve (ds : List RealBlock) (v : V n ds)
    (x : O n) (X : M n) (hX : Xᵀ = -X) :
    HasDerivAt (fun t => compactFiniteProfile ds v (x * InductionStages.expCurve X hX t))
      (compactFiniteProfile ds (realStandardDirection ds X v) x) 0 := by
  let L : V n ds →ₗ[ℂ] ℂ := (ContinuousMap.evalCLM ℂ x).toLinearMap.comp
    (compactFiniteProfile ds)
  have h := (isRealGKModule_realStandardModule n ds).2.2.1 (InductionStages.expCurve X hX) X
    (InductionStages.expCurve_zero X hX) (InductionStages.hasDerivAt_expCurve X hX) v L
  simpa only [L, LinearMap.comp_apply, ContinuousLinearMap.coe_coe, ContinuousMap.evalCLM_apply,
    compactFiniteProfile_realStandardRep, realStandardDirection_apply] using h

/-- In every rank, the supremum norm and finitely many skew directions control the matrix
Lipschitz constant of the compact profile of any compact-finite real standard vector. -/
def RealStandardProfileLipschitzStatement : Prop :=
  ∀ n : ℕ, ∃ (Γ : Finset (M n)) (C : ℝ), 0 < C ∧ (∀ X ∈ Γ, Xᵀ = -X) ∧
    ∀ (ds : List RealBlock) (v : V n ds) (x y : O n),
      ‖compactFiniteProfile ds v y - compactFiniteProfile ds v x‖ ≤
        C * (‖compactFiniteProfile ds v‖ +
          ∑ X ∈ Γ, ‖compactFiniteProfile ds (realStandardDirection ds X v)‖) *
          ‖(y : M n) - (x : M n)‖

set_option maxHeartbeats 800000 in
theorem realStandardProfileLipschitz : RealStandardProfileLipschitzStatement := by
  intro n
  classical
  let S : Submodule ℝ (M n) := { skewAdjoint (M n) with smul_mem' := fun c _ => skewAdjoint.smul_mem c }
  let b := Module.finBasis ℝ S
  let m := Module.finrank ℝ S
  let Z (i : Fin m) : M n := b i
  let Γ := Finset.univ.image Z
  let coord (i : Fin m) : S →L[ℝ] ℝ := (b.coord i).toContinuousLinearMap
  let B := 1 + ∑ i : Fin m, ‖coord i‖
  have hB : 1 ≤ B := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
    ContinuousLinearMap.opNorm_nonneg (coord i))
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  obtain ⟨C, hC, hlip⟩ := exists_lipschitz_bound_of_skew_derivatives n
  refine ⟨Γ, C * B, by positivity, ?_, ?_⟩
  · intro X hX
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hX
    have h := skewAdjoint.mem_iff.mp (b i).property
    simpa only [Z, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  · intro ds v x y
    let P := compactFiniteProfile (n := n) ds
    let F (X : M n) := P (realStandardDirection ds X v)
    let W := ∑ X ∈ Γ, ‖F X‖
    have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hS (X : M n) (hX : Xᵀ = -X) (k : O n) : ‖F X k‖ ≤ (B * W) * ‖X‖ := by
      let z : S := ⟨X, skewAdjoint.mem_iff.mpr (by
        simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
          using hX)⟩
      have hz : (∑ i : Fin m, b.repr z i • Z i) = X := by
        simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using congrArg Subtype.val (b.sum_repr z)
      let L : M n →ₗ[ℝ] C(O n, ℂ) :=
        (P.restrictScalars ℝ).comp (((LinearMap.applyₗ v).restrictScalars ℝ).comp
          (realStandardDirection ds))
      have hF : F X = ∑ i : Fin m, b.repr z i • F (Z i) := by
        change L X = ∑ i : Fin m, b.repr z i • L (Z i)
        rw [← hz, map_sum]
        simp only [map_smul]
      have hcoord (i : Fin m) : ‖b.repr z i‖ ≤ B * ‖X‖ := by
        have hi : ‖coord i‖ ≤ B := (Finset.single_le_sum (f := fun j => ‖coord j‖)
          (fun j _ => ContinuousLinearMap.opNorm_nonneg (coord j)) (Finset.mem_univ i)).trans
            (le_add_of_nonneg_left zero_le_one)
        have he : coord i z = b.repr z i := rfl
        rw [← he]
        exact ((coord i).le_opNorm z).trans (mul_le_mul_of_nonneg_right hi (norm_nonneg _))
      have hsum : (∑ i : Fin m, ‖F (Z i)‖) = W := by
        unfold W Γ
        rw [Finset.sum_image (fun a _ b' _ e => b.injective (Subtype.ext e))]
      calc
        _ ≤ ‖F X‖ := (F X).norm_coe_le_norm k
        _ ≤ ∑ i : Fin m, ‖b.repr z i‖ * ‖F (Z i)‖ := by
          rw [hF]
          simpa only [norm_smul] using norm_sum_le Finset.univ (fun i => b.repr z i • F (Z i))
        _ ≤ ∑ i : Fin m, (B * ‖X‖) * ‖F (Z i)‖ := by
          exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hcoord i) (norm_nonneg _)
        _ = (B * W) * ‖X‖ := by rw [← Finset.mul_sum, hsum]; ring
    have h := hlip (P v) (B * W) (by positivity) (fun z X hX =>
      ⟨F X z, hasDerivAt_compactFiniteProfile_expCurve ds v z X hX, hS X hX z⟩) x y
    calc
      _ ≤ C * (‖P v‖ + B * W) * ‖(y : M n) - (x : M n)‖ := h
      _ ≤ C * (B * (‖P v‖ + W)) * ‖(y : M n) - (x : M n)‖ := by
        have he : ‖P v‖ ≤ B * ‖P v‖ := le_mul_of_one_le_left (norm_nonneg _) hB
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (by rw [mul_add]; exact add_le_add he le_rfl) hC.le) (norm_nonneg _)
      _ = _ := by change _ = (C * B) * (‖P v‖ + W) * ‖(y : M n) - (x : M n)‖; ring

end Langlands.Archimedean
