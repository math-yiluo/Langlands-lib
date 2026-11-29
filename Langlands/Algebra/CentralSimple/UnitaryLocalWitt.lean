import Langlands.Shimura.Unitary.LocalHermitianWitt

/-! # Gram congruences for Hermitian matrices over a quadratic extension of a local field -/

noncomputable section

set_option linter.unusedSectionVars false

universe u

namespace Langlands.CentralSimple.UnitaryLocalWitt

open Langlands.GroupScheme Langlands.GroupScheme.SU3Root Langlands.GroupScheme.HermitianRoot
open Langlands.Shimura Langlands.Shimura.FiniteUnitary

open MultiHyperbolic

def blockOrder {r m n : ℕ} (h : r + (m + r) = n) :
    Index (Fin r) (Fin m) ≃ Fin n :=
  ((Equiv.sumCongr (Equiv.refl (Fin r))
    ((Equiv.sumCongr (Equiv.refl (Fin m)) Fin.revPerm).trans finSumFinEquiv)).trans
    finSumFinEquiv).trans (finCongr h)

@[simp] theorem blockOrder_top {r m n : ℕ} (h : r + (m + r) = n) (i : Fin r) :
    (blockOrder h (Sum.inl i)).val = i.val := by simp [blockOrder]

@[simp] theorem blockOrder_middle {r m n : ℕ} (h : r + (m + r) = n) (i : Fin m) :
    (blockOrder h (Sum.inr (Sum.inl i))).val = r + i.val := by simp [blockOrder]

@[simp] theorem blockOrder_bottom {r m n : ℕ} (h : r + (m + r) = n) (i : Fin r) :
    (blockOrder h (Sum.inr (Sum.inr i))).val = r + (m + (r - (i.val + 1))) := by
  simp [blockOrder, Fin.val_rev]

theorem maxWittGram_blockOrder (L : Type v) [Field L] {r m n : ℕ}
    (h : r + (m + r) = n) (hm : m ≤ 1) (i j : Index (Fin r) (Fin m)) :
    maxWittGram L n (blockOrder h i) (blockOrder h j) =
      MultiHyperbolic.gram (1 : Matrix (Fin m) (Fin m) L) i j := by
  have hrev (a b : Index (Fin r) (Fin m)) :
      (blockOrder h a).rev = blockOrder h b ↔
        (blockOrder h a).val + (blockOrder h b).val + 1 = n := by
    rw [Fin.ext_iff, Fin.val_rev]
    have ha := (blockOrder h a).isLt
    have hb := (blockOrder h b).isLt
    omega
  rcases i with i | i | i <;> rcases j with j | j | j <;>
    simp only [maxWittGram, hrev, blockOrder_top, blockOrder_middle, blockOrder_bottom,
      MultiHyperbolic.gram, Matrix.one_apply, Fin.ext_iff] <;>
    split_ifs <;> first | rfl | exfalso; omega

theorem exists_block_gram_congruence {L : Type v} [Field L]
    {k : RingInvolution L} {n r : ℕ} (H : HermitianMatrix.Form k (Fin n))
    (D : HyperbolicDecomposition H.linearFirst r)
    (order : Index (Fin r) (Fin D.middleDimension) ≃ Fin n) :
    ∃ P : (Matrix (Fin n) (Fin n) L)ˣ,
      HermitianMatrix.adjoint k (P : Matrix (Fin n) (Fin n) L) *
          (H.gram : Matrix (Fin n) (Fin n) L) * (P : Matrix (Fin n) (Fin n) L) =
        (MultiHyperbolic.gram D.middleGram).submatrix order.symm order.symm := by
  let M := Matrix (Fin n) (Fin n) L
  let f : (Fin n → L) ≃ₗ[L] (Fin n → L) :=
    (LinearEquiv.piCongrLeft' L (fun _ => L) order.symm).trans D.functionCoordinates.symm
  let P : Mˣ := coordinateMatrix f
  have hf (j : Fin n) : f (Pi.single j 1) =
      D.functionCoordinates.symm (Pi.single (order.symm j) 1) := by
    simp only [f, LinearEquiv.trans_apply]
    apply congrArg D.functionCoordinates.symm
    ext i
    simp [Pi.single_apply, order.eq_symm_apply]
  have hP : HermitianMatrix.adjoint k (P : M) * (H.gram : M) * (P : M) =
      (MultiHyperbolic.gram D.middleGram).submatrix order.symm order.symm := by
    apply Matrix.ext
    intro i j
    change ((((P : M).map k.bar).transpose * (H.gram : M) * (P : M)) i j) = _
    rw [coordinateMatrix_congruence_apply, ← H.linearFirst_eq_dotProduct, hf, hf]
    exact D.functionCoordinates_basis_pairing _ _
  exact ⟨P, hP⟩


/-- The antidiagonal Gram matrix has determinant `(-1)^⌊n/2⌋`. -/
theorem det_maxWittGram (L : Type*) [Field L] (n : ℕ) :
    (maxWittGram L n).det = (-1) ^ (n / 2) := by
  have h : n / 2 + (n % 2 + n / 2) = n := by omega
  have hm : n % 2 ≤ 1 := by omega
  let order := blockOrder (r := n / 2) (m := n % 2) (n := n) h
  have he : (maxWittGram L n).submatrix order order =
      MultiHyperbolic.gram (α := Fin (n / 2)) (1 : Matrix (Fin (n % 2)) (Fin (n % 2)) L) := by
    ext i j
    exact maxWittGram_blockOrder L h hm i j
  rw [← Matrix.det_submatrix_equiv_self order, he, MultiHyperbolic.det_gram, Matrix.det_one,
    mul_one, Fintype.card_fin]

section Matrices

variable {K L : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [Algebra K L]
  [Algebra.IsQuadraticExtension K L] [Algebra.IsSeparable K L] {n : ℕ}
  (c : AlgebraInvolution K L) (hbar : ∀ x, (fieldInvolution K L).bar x = c x)

local notation "M" => Matrix (Fin n) (Fin n) L
local notation "θ" => matrixTranspose c n

theorem transpose_diagonal (a : Fin n → L) :
    θ (Matrix.diagonal a) = Matrix.diagonal (fun i => c (a i)) := by
  apply Matrix.ext
  intro i j
  by_cases h : i = j
  · subst j
    simp
  · simp [Matrix.diagonal_apply_ne, h, Ne.symm h]

include hbar in
theorem exists_odd_gram_congruence (hn : Odd n)
    (H : Mˣ) (hH : θ (H : M) = H) :
    ∃ (P : Mˣ) (b : Lˣ),
      θ (P : M) * (H : M) * (P : M) = (b : L) • maxWittGram L n := by
  have hθ (X : M) : θ X = HermitianMatrix.adjoint (fieldInvolution K L) X := by
    apply Matrix.ext
    intro i j
    exact (hbar (X j i)).symm
  let H' : HermitianMatrix.Form (fieldInvolution K L) (Fin n) :=
    ⟨H, (hθ H).symm.trans hH⟩
  obtain ⟨r, D, hD⟩ := exists_local_hyperbolicDecomposition
    H'.linearFirst H'.bar_linearFirst H'.linearFirst_nondegenerate
  have hr := D.finrank_eq
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hr
  obtain ⟨k, hk⟩ := hn
  have hm : D.middleDimension = 1 := by omega
  let order := blockOrder (r := r) (m := D.middleDimension) (n := n) (by omega)
  obtain ⟨P, hP'⟩ := exists_block_gram_congruence H' D order
  have hP : θ (P : M) * (H : M) * (P : M) =
      (MultiHyperbolic.gram D.middleGram).submatrix order.symm order.symm := by
    rw [hθ]
    exact hP'
  let i₀ : Fin D.middleDimension := ⟨0, by omega⟩
  let δ := D.middleGram i₀ i₀
  let X := (θ).units P * H * P
  have hX : (X : M) = (MultiHyperbolic.gram D.middleGram).submatrix order.symm order.symm := hP
  have hδ : δ ≠ 0 := by
    intro h
    apply Matrix.GeneralLinearGroup.det_ne_zero X
    apply Matrix.det_eq_zero_of_column_eq_zero (order (Sum.inr (Sum.inl i₀)))
    intro i
    rw [hX]
    change MultiHyperbolic.gram D.middleGram (order.symm i)
      (order.symm (order (Sum.inr (Sum.inl i₀)))) = 0
    rw [Equiv.symm_apply_apply]
    rcases order.symm i with j | j | j <;> simp [MultiHyperbolic.gram]
    · have hj : j = i₀ := Fin.ext (by have := j.isLt; omega)
      simpa [hj, δ] using h
  have hX' : θ (X : M) = X := by
    change θ (θ (P : M) * (H : M) * (P : M)) = θ (P : M) * (H : M) * (P : M)
    simp only [AlgebraInvolution.apply_mul, AlgebraInvolution.apply_apply, hH, mul_assoc]
  have hfix : c δ = δ := by
    have he := congrArg (fun Y : M => Y (order (Sum.inr (Sum.inl i₀)))
      (order (Sum.inr (Sum.inl i₀)))) hX'
    simpa only [matrixTranspose_apply, hX, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      MultiHyperbolic.gram, δ] using he
  let b := Units.mk0 δ hδ
  let w : Index (Fin r) (Fin D.middleDimension) → Lˣ := Sum.elim (fun _ => b) (fun _ => 1)
  let Q : Mˣ := GeneralLinear.diagonalMatrixUnits L (fun i => w (order.symm i))
  refine ⟨P * Q, b, ?_⟩
  simp only [Units.val_mul, AlgebraInvolution.apply_mul]
  rw [show θ (Q : M) * θ (P : M) * (H : M) * ((P : M) * (Q : M)) =
    θ (Q : M) * (θ (P : M) * (H : M) * (P : M)) * (Q : M) by simp only [mul_assoc],
    hP, GeneralLinear.diagonalMatrixUnits_val, transpose_diagonal]
  apply Matrix.ext
  intro i j
  obtain ⟨i, rfl⟩ := order.surjective i
  obtain ⟨j, rfl⟩ := order.surjective j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply]
  simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rw [show maxWittGram L n (order i) (order j) =
    MultiHyperbolic.gram (1 : Matrix (Fin D.middleDimension) (Fin D.middleDimension) L) i j
      from maxWittGram_blockOrder L _ (by omega) i j]
  rcases i with i | i | i <;> rcases j with j | j | j <;>
    simp [MultiHyperbolic.gram, w, b, hfix, mul_ite, ite_mul]
  · have hi : i = i₀ := Fin.ext (by have := i.isLt; omega)
    have hj : j = i₀ := Fin.ext (by have := j.isLt; omega)
    subst i
    subst j
    simp [δ]

include hbar in
theorem exists_even_gram_congruence (hn : Even n)
    (H : Mˣ) (hH : θ (H : M) = H) {b : L}
    (hb : c b * b = (-1) ^ (n / 2) * (H : M).det) :
    ∃ P : Mˣ, θ (P : M) * (H : M) * (P : M) = maxWittGram L n := by
  have hθ (X : M) : θ X = HermitianMatrix.adjoint (fieldInvolution K L) X := by
    ext i j
    exact (hbar (X j i)).symm
  let H' : HermitianMatrix.Form (fieldInvolution K L) (Fin n) :=
    ⟨H, (hθ H).symm.trans hH⟩
  have hb' : (fieldInvolution K L).bar b * b = H'.signedDeterminant := by
    rw [hbar]
    exact hb
  obtain ⟨r, D, hD⟩ := exists_local_hyperbolicDecomposition
    H'.linearFirst H'.bar_linearFirst H'.linearFirst_nondegenerate
  let U := D.completeOfSignedDeterminant H' hD hn hb'
  have hm : U.val.middleDimension = 0 := U.property
  have hdim : n = U.val.middleDimension + 2 * (n / 2) := by simpa using U.val.finrank_eq
  let order := blockOrder (r := n / 2) (m := U.val.middleDimension) (n := n) (by omega)
  obtain ⟨P, hP⟩ := exists_block_gram_congruence H' U.val order
  have hmid : U.val.middleGram = 1 := by
    ext i j
    exact False.elim (by have hi := i.isLt; omega)
  refine ⟨P, ?_⟩
  rw [hθ, show (H : M) = (H'.gram : M) by rfl, hP, hmid]
  ext i j
  obtain ⟨i, rfl⟩ := order.surjective i
  obtain ⟨j, rfl⟩ := order.surjective j
  simpa only [Matrix.submatrix_apply, Equiv.symm_apply_apply] using
    (maxWittGram_blockOrder L _ (by omega) i j).symm


omit [Algebra.IsSeparable K L] in
private theorem basisChange_inv_apply (P : Mˣ) (X : M) :
    matrixBasisChange (R := K) P⁻¹ (matrixBasisChange (R := K) P X) = X := by
  simp only [matrixBasisChange_apply, inv_inv, ← mul_assoc, Units.mul_inv, one_mul]
  rw [mul_assoc, Units.mul_inv, mul_one]

include hbar in
/-- A Hermitian Gram matrix is congruent to a scalar multiple of the antidiagonal one, under
the determinant condition in even dimension. -/
theorem exists_gram_congruence_scalar (H : Mˣ) (hH : θ (H : M) = H)
    (hdet : Odd n ∨ ∃ b : L, c b * b = (-1) ^ (n / 2) * (H : M).det) :
    ∃ (P : Mˣ) (b : Lˣ), θ (P : M) * (H : M) * (P : M) = (b : L) • maxWittGram L n := by
  rcases hdet with hn | ⟨b, hb⟩
  · exact exists_odd_gram_congruence c hbar hn H hH
  · by_cases hn : Odd n
    · exact exists_odd_gram_congruence c hbar hn H hH
    · obtain ⟨P, hP⟩ := exists_even_gram_congruence c hbar (Nat.not_odd_iff_even.1 hn) H hH hb
      exact ⟨P, 1, by rw [hP, Units.val_one, one_smul]⟩

include hbar in
/-- The adjoint involution of a Hermitian Gram matrix is conjugate by a coordinate change to the
maximal-Witt adjoint, under the determinant condition in even dimension. -/
theorem exists_basisChange_maxWittAdjoint (H : Mˣ) (hH : θ (H : M) = H)
    (hdet : Odd n ∨ ∃ b : L, c b * b = (-1) ^ (n / 2) * (H : M).det) :
    ∃ P : Mˣ, ∀ X : M, matrixBasisChange (R := K) P ((θ).adjoint H hH X) =
      maxWittAdjoint c n (matrixBasisChange (R := K) P X) := by
  obtain ⟨P, b, hP⟩ := exists_gram_congruence_scalar c hbar H hH hdet
  let J : Mˣ := maxWittUnit n
  let U := Units.map (algebraMap L M).toMonoidHom b * J
  have hPU : θ (P : M) * (H : M) * (P : M) = U := by
    rw [hP, Algebra.smul_def]
    rfl
  have hU : θ (U : M) = U := by
    rw [← hPU]
    simp only [AlgebraInvolution.apply_mul, AlgebraInvolution.apply_apply, hH, mul_assoc]
  refine ⟨P, fun X => ?_⟩
  rw [matrixBasisChange_adjoint θ H U P hH hU hPU,
    adjoint_apply_of_scalar_gram θ U J hU (maxWittGram_selfAdjoint c n) b rfl]
  rfl

include hbar in
/-- Two Hermitian Gram matrices satisfying the determinant condition in even dimension have
adjoint involutions conjugate by a coordinate change. -/
theorem exists_basisChange_adjoint (H G : Mˣ) (hH : θ (H : M) = H) (hG : θ (G : M) = G)
    (hdetH : Odd n ∨ ∃ b : L, c b * b = (-1) ^ (n / 2) * (H : M).det)
    (hdetG : Odd n ∨ ∃ b : L, c b * b = (-1) ^ (n / 2) * (G : M).det) :
    ∃ Q : Mˣ, ∀ X : M, matrixBasisChange (R := K) Q ((θ).adjoint H hH X) =
      (θ).adjoint G hG (matrixBasisChange (R := K) Q X) := by
  obtain ⟨P₁, hP₁⟩ := exists_basisChange_maxWittAdjoint c hbar H hH hdetH
  obtain ⟨P₂, hP₂⟩ := exists_basisChange_maxWittAdjoint c hbar G hG hdetG
  have hcomp (X : M) : matrixBasisChange (R := K) (P₁ * P₂⁻¹) X =
      matrixBasisChange (R := K) P₂⁻¹ (matrixBasisChange (R := K) P₁ X) := by
    simp only [matrixBasisChange_apply, _root_.mul_inv_rev, inv_inv, Units.val_mul, mul_assoc]
  refine ⟨P₁ * P₂⁻¹, fun X => ?_⟩
  rw [hcomp, hcomp, hP₁]
  set Y := matrixBasisChange (R := K) P₁ X
  have h := hP₂ (matrixBasisChange (R := K) P₂⁻¹ Y)
  have hY : matrixBasisChange (R := K) P₂ (matrixBasisChange (R := K) P₂⁻¹ Y) = Y := by
    simpa using basisChange_inv_apply (K := K) P₂⁻¹ Y
  rw [hY] at h
  rw [← h, basisChange_inv_apply]

end Matrices

end Langlands.CentralSimple.UnitaryLocalWitt
