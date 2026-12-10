import Langlands.Shimura.Unitary.SignatureBoostLieCoordinates
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Matrix.StdBasis

/-!
# Gram factor of the rectangular boost directions

Each complex cross entry has two real coordinates, and each has squared trace
length two. The square root of the absolute trace Gram determinant therefore
has a factor two for every complex cross entry.
-/

open Matrix

namespace Langlands.Shimura

noncomputable section

set_option autoImplicit false

variable {n r : ℕ} {ιPos ιNeg : Type*}

local notation "Pos" => Fin (min n r)
local notation "Neg" => Fin (n - min n r)
local notation "Q" => Pos × Neg × Fin 2
local notation "Std" => Matrix (Fin n) (Fin n) ℂ
local notation "K₊" => skewAdjoint.submodule ℝ (Matrix Pos Pos ℂ)
local notation "K₋" => skewAdjoint.submodule ℝ (Matrix Neg Neg ℂ)
local notation "V" => skewCommutant (signatureAdjoint n r) (1 : Std)
local notation "bQ" => Complex.basisOneI.matrix Pos Neg

/-- The matrix units with coefficients `1` and `I`, followed by bases of the
two compact Lie algebras. -/
def signatureBoostLieBasis (bPos : Module.Basis ιPos ℝ K₊) (bNeg : Module.Basis ιNeg ℝ K₋) :
    Module.Basis (Q ⊕ (ιPos ⊕ ιNeg)) ℝ V :=
  ((bQ).prod (bPos.prod bNeg)).map (signatureBoostLieCoordinates (n := n) (r := r))

private theorem cross_basis_pair (i j : Q) :
    ∑ a : Pos, ∑ b : Neg, (((bQ i) a b).re * ((bQ j) a b).re +
      ((bQ i) a b).im * ((bQ j) a b).im) = if i = j then 1 else 0 := by
  obtain ⟨a, b, k⟩ := i
  obtain ⟨a', b', l⟩ := j
  simp only [Module.Basis.matrix_apply]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · rw [Matrix.single_apply_same]
      by_cases ha : a' = a
      · subst a'
        by_cases hb : b' = b
        · subst b'
          rw [Matrix.single_apply_same]
          fin_cases k <;> fin_cases l <;> simp [Complex.coe_basisOneI]
        · have hb' : b ≠ b' := Ne.symm hb
          simp [hb, hb']
      · have ha' : a ≠ a' := Ne.symm ha
        simp [Matrix.single_apply_of_row_ne ha, ha']
    · intro y _ hy
      simp [Matrix.single_apply, Ne.symm hy]
    · simp
  · intro x _ hx
    simp [Matrix.single_apply_of_row_ne (Ne.symm hx)]
  · simp

private def traceGram {α κ : Type*} [Fintype α] (B : κ → Matrix α α ℂ) : Matrix κ κ ℝ :=
  Matrix.of fun i j => (trace (B i * B j)).re

/-- The three groups of basis vectors are pairwise orthogonal for the real
trace pairing. The Gram matrix on the cross directions is diagonal. -/
theorem signatureBoostLieBasis_trace_gram
    (bPos : Module.Basis ιPos ℝ K₊) (bNeg : Module.Basis ιNeg ℝ K₋) :
    traceGram (fun i => (signatureBoostLieBasis (n := n) (r := r) bPos bNeg i).val) =
      fromBlocks (diagonal fun _ : Q => (2 : ℝ)) 0 0
        (fromBlocks (traceGram fun i => (bPos i).val) 0 0 (traceGram fun j => (bNeg j).val)) := by
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
    simp only [traceGram, Matrix.of_apply, signatureBoostLieBasis, Module.Basis.map_apply,
      Module.Basis.prod_apply, Sum.elim_inl, Sum.elim_inr, Function.comp_apply,
      LinearMap.inl_apply, LinearMap.inr_apply]
  all_goals rw [re_trace_signatureBoostLieCoordinates_mul]
  all_goals simp [cross_basis_pair, Matrix.diagonal_apply, mul_ite]

variable [Fintype ιPos] [DecidableEq ιPos] [Fintype ιNeg] [DecidableEq ιNeg]

/-- In the assembled basis the trace volume is the product of the two compact
trace volumes times \(2^{\min(n,r)(n-\min(n,r))}\). -/
theorem sqrt_abs_det_signatureBoostLieBasis_trace_gram
    (bPos : Module.Basis ιPos ℝ K₊) (bNeg : Module.Basis ιNeg ℝ K₋) :
    Real.sqrt |(traceGram (fun i => (signatureBoostLieBasis (n := n) (r := r) bPos bNeg i).val)).det| =
      (2 : ℝ) ^ (min n r * (n - min n r)) *
        Real.sqrt |(traceGram fun i => (bPos i).val).det| *
        Real.sqrt |(traceGram fun j => (bNeg j).val).det| := by
  have hcard : Fintype.card Q = (min n r * (n - min n r)) * 2 := by
    simp [Nat.mul_assoc]
  rw [signatureBoostLieBasis_trace_gram, det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁,
    det_diagonal, Finset.prod_const, Finset.card_univ, hcard, pow_mul,
    abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (pow_nonneg (by norm_num) _), Real.sqrt_mul (abs_nonneg _), mul_assoc]

end

end Langlands.Shimura
