import Langlands.Representation.RealReductive.Vogan.BlockRealParabolic
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic.LinearCombination

/-! # Paired complex coordinates for real block parabolics -/

set_option autoImplicit false

namespace Langlands.RealReductive

variable {I : Type} [Fintype I] [DecidableEq I]

local notation "cc" => starRingEnd ℂ

private noncomputable def plusCoefficient : ℂ := (1 + Complex.I) / 2
private noncomputable def minusCoefficient : ℂ := (1 - Complex.I) / 2

private theorem coefficients_product : plusCoefficient * minusCoefficient = 1 / 2 := by
  unfold plusCoefficient minusCoefficient
  linear_combination -(1 / 4 : ℂ) * Complex.I_mul_I

private theorem coefficients_sum_sq : plusCoefficient * plusCoefficient + minusCoefficient * minusCoefficient = 0 := by
  unfold plusCoefficient minusCoefficient
  linear_combination (1 / 2 : ℂ) * Complex.I_mul_I

/-- Involutive pairing of the indices gives two real projections
`(1 ± σ)/2`. Multiplying the negative projection by `I` gives this
change of basis from the paired complex coordinates. -/
noncomputable def blockPairedBasis (σ : Equiv.Perm I) : Matrix I I ℂ :=
  plusCoefficient • (1 : Matrix I I ℂ) + minusCoefficient • σ.permMatrix ℂ

private noncomputable def blockPairedBasisInverse (σ : Equiv.Perm I) : Matrix I I ℂ :=
  minusCoefficient • (1 : Matrix I I ℂ) + plusCoefficient • σ.permMatrix ℂ

omit [Fintype I] [DecidableEq I] in
private theorem perm_inv_eq_of_involutive {σ : Equiv.Perm I} (hσ : Function.Involutive σ) : σ⁻¹ = σ :=
  Equiv.ext fun i => σ.injective ((σ.apply_symm_apply i).trans (hσ i).symm)

private theorem permMatrix_mul_self_of_involutive {σ : Equiv.Perm I} (hσ : Function.Involutive σ) :
    σ.permMatrix ℂ * σ.permMatrix ℂ = 1 := by
  rw [← Matrix.permMatrix_mul, show σ * σ = 1 from Equiv.ext hσ, Matrix.permMatrix_one]

private theorem scalarCombination_mul_of_square_one (S : Matrix I I ℂ) (hS : S * S = 1)
    (a b c d : ℂ) :
    (a • (1 : Matrix I I ℂ) + b • S) * (c • (1 : Matrix I I ℂ) + d • S) =
      (a * c + b * d) • (1 : Matrix I I ℂ) + (a * d + b * c) • S := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hS, smul_add, smul_smul, add_smul]
  rw [mul_comm c a, mul_comm c b, mul_comm d a, mul_comm d b]
  abel

private theorem blockPairedBasis_square {σ : Equiv.Perm I} (hσ : Function.Involutive σ) :
    blockPairedBasis σ * blockPairedBasis σ = σ.permMatrix ℂ := by
  unfold blockPairedBasis
  rw [scalarCombination_mul_of_square_one _ (permMatrix_mul_self_of_involutive hσ), coefficients_sum_sq]
  rw [mul_comm minusCoefficient plusCoefficient, coefficients_product]
  norm_num

private theorem blockPairedBasis_mul_perm {σ : Equiv.Perm I} (hσ : Function.Involutive σ) :
    blockPairedBasis σ * σ.permMatrix ℂ = blockPairedBasisInverse σ := by
  unfold blockPairedBasis blockPairedBasisInverse
  simp only [add_mul, smul_mul_assoc, one_mul, permMatrix_mul_self_of_involutive hσ]
  exact add_comm _ _

private theorem perm_mul_blockPairedBasis {σ : Equiv.Perm I} (hσ : Function.Involutive σ) :
    σ.permMatrix ℂ * blockPairedBasis σ = blockPairedBasisInverse σ := by
  unfold blockPairedBasis blockPairedBasisInverse
  simp only [mul_add, mul_smul_comm, mul_one, permMatrix_mul_self_of_involutive hσ]
  exact add_comm _ _

private theorem perm_mul_blockPairedBasisInverse {σ : Equiv.Perm I} (hσ : Function.Involutive σ) :
    σ.permMatrix ℂ * blockPairedBasisInverse σ = blockPairedBasis σ := by
  rw [← perm_mul_blockPairedBasis hσ, ← mul_assoc, permMatrix_mul_self_of_involutive hσ, one_mul]

private theorem blockPairedBasisInverse_mul_perm {σ : Equiv.Perm I} (hσ : Function.Involutive σ) :
    blockPairedBasisInverse σ * σ.permMatrix ℂ = blockPairedBasis σ := by
  rw [← blockPairedBasis_mul_perm hσ, mul_assoc, permMatrix_mul_self_of_involutive hσ, mul_one]

/-- The paired change of basis is invertible, with inverse obtained by
interchanging the two scalar coefficients. -/
noncomputable def blockPairedBasisUnit (σ : Equiv.Perm I) (hσ : Function.Involutive σ) :
    (Matrix I I ℂ)ˣ where
  val := blockPairedBasis σ
  inv := blockPairedBasisInverse σ
  val_inv := by
    rw [← blockPairedBasis_mul_perm hσ, ← mul_assoc, blockPairedBasis_square hσ,
      permMatrix_mul_self_of_involutive hσ]
  inv_val := by
    rw [← perm_mul_blockPairedBasis hσ, mul_assoc, blockPairedBasis_square hσ,
      permMatrix_mul_self_of_involutive hσ]

omit [Fintype I] in
private theorem permMatrix_conj (σ : Equiv.Perm I) : (σ.permMatrix ℂ).map cc = σ.permMatrix ℂ := by
  ext i j
  change star ((σ.permMatrix ℂ) i j) = _
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  by_cases h : j ∈ some (σ i) <;> simp [h]

omit [Fintype I] in
private theorem blockPairedBasis_conj (σ : Equiv.Perm I) :
    (blockPairedBasis σ).map cc = blockPairedBasisInverse σ := by
  have ha : star plusCoefficient = minusCoefficient := by
    simp [plusCoefficient, minusCoefficient, sub_eq_add_neg]
  have hb : star minusCoefficient = plusCoefficient := by rw [← ha, star_star]
  ext i j
  have hSi : star ((σ.permMatrix ℂ) i j) = (σ.permMatrix ℂ) i j :=
    congrArg (fun M : Matrix I I ℂ => M i j) (permMatrix_conj σ)
  simp only [blockPairedBasis, blockPairedBasisInverse, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, starRingEnd_apply, star_add, star_mul, ha, hb, hSi]
  have hOne : star ((1 : Matrix I I ℂ) i j) = (1 : Matrix I I ℂ) i j := by
    rw [Matrix.one_apply]
    split <;> simp
  rw [hOne]
  ring

omit [Fintype I] in
private theorem blockPairedBasisInverse_conj (σ : Equiv.Perm I) :
    (blockPairedBasisInverse σ).map cc = blockPairedBasis σ := by
  rw [← blockPairedBasis_conj]
  ext i j
  exact star_star _

private theorem reversal_sandwich_entry {σ : Equiv.Perm I} (hσ : Function.Involutive σ)
    (M : Matrix I I ℂ) (i j : I) :
    (σ.permMatrix ℂ * M * σ.permMatrix ℂ) i j = M (σ i) (σ j) := by
  change ((σ.toPEquiv.toMatrix : Matrix I I ℂ) * M * (σ.toPEquiv.toMatrix : Matrix I I ℂ)) i j = _
  rw [PEquiv.mul_toMatrix_toPEquiv, PEquiv.toMatrix_toPEquiv_mul, Matrix.submatrix_apply, Matrix.submatrix_apply]
  exact congrArg (M (σ i)) (congrArg (fun ρ : Equiv.Perm I => ρ j) (perm_inv_eq_of_involutive hσ))

omit [Fintype I] in
private theorem blockPairedBasis_transpose {σ : Equiv.Perm I} (hσ : Function.Involutive σ) :
    (blockPairedBasis σ).transpose = blockPairedBasis σ := by
  simp [blockPairedBasis, perm_inv_eq_of_involutive hσ]

omit [Fintype I] in
private theorem blockPairedBasisInverse_transpose {σ : Equiv.Perm I} (hσ : Function.Involutive σ) :
    (blockPairedBasisInverse σ).transpose = blockPairedBasisInverse σ := by
  simp [blockPairedBasisInverse, perm_inv_eq_of_involutive hσ]

/-- In the paired basis, ordinary real conjugation becomes conjugation
of entries followed by reversal of both indices. -/
def BlockPairedRealCoordinatesStatement : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (σ : Equiv.Perm I) (hσ : Function.Involutive σ)
    (M : Matrix I I ℂ), IsRealUnderBlockReversal σ M ↔
      ∃ X : Matrix I I ℝ,
        (↑((blockPairedBasisUnit σ hσ)⁻¹) : Matrix I I ℂ) * X.map Complex.ofReal *
          (↑(blockPairedBasisUnit σ hσ) : Matrix I I ℂ) = M

set_option maxHeartbeats 2600000 in
theorem blockPairedRealCoordinates : BlockPairedRealCoordinatesStatement := by
  intro I _ _ σ hσ M
  let P := blockPairedBasis σ
  let Q := blockPairedBasisInverse σ
  let S := σ.permMatrix ℂ
  have hQP : Q * P = 1 := (blockPairedBasisUnit σ hσ).inv_val
  have hPS : P * S = Q := blockPairedBasis_mul_perm hσ
  have hSP : S * P = Q := perm_mul_blockPairedBasis hσ
  have hQS : Q * S = P := blockPairedBasisInverse_mul_perm hσ
  constructor
  · intro hm
    let X := P * M * Q
    have hMapM : M.map cc = S * M * S := by
      ext i j
      rw [reversal_sandwich_entry hσ]
      have h := hm (σ i) (σ j)
      simpa only [Matrix.map_apply, starRingEnd_apply, hσ i, hσ j] using h
    have hConj : X.map cc = X := by
      change (blockPairedBasis σ * M * blockPairedBasisInverse σ).map cc = P * M * Q
      rw [Matrix.map_mul, Matrix.map_mul, blockPairedBasis_conj, hMapM, blockPairedBasisInverse_conj]
      change Q * (S * M * S) * P = P * M * Q
      rw [← mul_assoc Q (S * M) S, ← mul_assoc Q S M, hQS,
        mul_assoc (P * M) S P, hSP]
    refine ⟨X.map Complex.re, ?_⟩
    have hRealX : (X.map Complex.re).map Complex.ofReal = X := by
      ext i j
      have hi := congrArg (fun Y : Matrix I I ℂ => (Y i j).im) hConj
      change (star (X i j)).im = (X i j).im at hi
      rw [Complex.star_def, Complex.conj_im] at hi
      apply Complex.ext
      · rfl
      · change (0 : ℝ) = (X i j).im
        linarith
    change Q * (X.map Complex.re).map Complex.ofReal * P = M
    rw [hRealX]
    dsimp only [X]
    rw [← mul_assoc Q (P * M) Q, ← mul_assoc Q P M, hQP, one_mul, mul_assoc M Q P, hQP, mul_one]
  · rintro ⟨X, rfl⟩
    let Y := X.map Complex.ofReal
    have hRealY : Y.map cc = Y := by ext i j; simp [Y]
    have hConj : (Q * Y * P).map cc = S * (Q * Y * P) * S := by
      change (blockPairedBasisInverse σ * Y * blockPairedBasis σ).map cc = _
      rw [Matrix.map_mul, Matrix.map_mul, blockPairedBasisInverse_conj, hRealY, blockPairedBasis_conj]
      change P * Y * Q = S * (Q * Y * P) * S
      rw [← mul_assoc S (Q * Y) P, ← mul_assoc S Q Y, perm_mul_blockPairedBasisInverse hσ,
        mul_assoc (P * Y) P S, hPS]
    intro i j
    have h := congrArg (fun W : Matrix I I ℂ => W (σ i) (σ j)) hConj
    rw [reversal_sandwich_entry hσ] at h
    change star ((Q * Y * P) (σ i) (σ j)) = (Q * Y * P) i j
    simpa only [Matrix.map_apply, starRingEnd_apply, hσ i, hσ j] using h

/-- In the paired basis, the negative transpose is the Cartan operation
used by the block parabolic normalizer calculation. -/
theorem blockPairedCartan {σ : Equiv.Perm I} (hσ : Function.Involutive σ) (X : Matrix I I ℂ) :
    let B := blockPairedBasisUnit σ hσ
    blockReversalCartan σ ((↑(B⁻¹) : Matrix I I ℂ) * X * (B : Matrix I I ℂ)) =
      (↑(B⁻¹) : Matrix I I ℂ) * (-X.transpose) * (B : Matrix I I ℂ) := by
  intro B
  let P := blockPairedBasis σ
  let Q := blockPairedBasisInverse σ
  let S := σ.permMatrix ℂ
  have heq : S * (Q * X * P).transpose * S = Q * X.transpose * P := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul]
    change S * ((blockPairedBasis σ).transpose * (X.transpose * (blockPairedBasisInverse σ).transpose)) * S = _
    rw [blockPairedBasis_transpose hσ, blockPairedBasisInverse_transpose hσ]
    change S * (P * (X.transpose * Q)) * S = _
    rw [← mul_assoc S P (X.transpose * Q), perm_mul_blockPairedBasis hσ,
      ← mul_assoc Q X.transpose Q, mul_assoc (Q * X.transpose) Q S, blockPairedBasisInverse_mul_perm hσ]
  ext i j
  have h := congrArg (fun Y : Matrix I I ℂ => Y i j) heq
  change -(Q * X * P) (σ j) (σ i) = (Q * (-X.transpose) * P) i j
  rw [reversal_sandwich_entry hσ, Matrix.transpose_apply] at h
  rw [h, mul_neg, neg_mul, Matrix.neg_apply]

end Langlands.RealReductive
