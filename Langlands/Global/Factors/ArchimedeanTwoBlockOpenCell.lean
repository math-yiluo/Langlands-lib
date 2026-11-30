import Langlands.Global.Factors.CuspidalPairEisensteinArchimedeanLocalJacquetStatement
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # Block geometry of the open cell at a real or complex place

For `K = ℝ` or `ℂ`, `N = r + t + 2` and the upper parabolic `P = MU` of `GL_N(K)` with blocks
of sizes `r + 1` and `t + 1`, this module writes the Levi embedding, the parabolic, Shahidi's
block Weyl representative `w` and the exchanged radical `u'(X)` in block coordinates, proves
`w u'(X) = n̄(X) w` with `n̄(X) = [[I, 0], [X, I]]`, and computes the Levi part of any
factorization `w u'(X) = p k` with `p ∈ P(K)` and `k` unitary: its second diagonal block `m₂`
satisfies `m₂ m₂* = I + X X*`, the two blocks have `‖det m₁‖ ‖det m₂‖ = 1`, and
`δ_P(m) = ‖det m₂‖^(-[K:ℝ] N)`. Finally `det(I + X X*) ≥ 1 + ∑ ‖X_ij‖²`. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Matrix
open scoped ComplexOrder

namespace Langlands.Global.CuspidalPairEisenstein.LocalJacquet.OpenCell

variable {K : Type} [RCLike K] {r t : ℕ}

variable (r t) in
/-- The coordinates `Fin (r + 1) ⊕ Fin (t + 1)` of `Fin (r + t + 2)`, first block first. -/
def blockEquiv : Fin (r + 1) ⊕ Fin (t + 1) ≃ Fin (r + t + 2) :=
  finSumFinEquiv.trans (finCongr (by omega))

variable (r t) in
/-- The coordinates `Fin (t + 1) ⊕ Fin (r + 1)` of `Fin (r + t + 2)`, exchanged block sizes. -/
def swapBlockEquiv : Fin (t + 1) ⊕ Fin (r + 1) ≃ Fin (r + t + 2) :=
  finSumFinEquiv.trans (finCongr (by omega))

@[simp] theorem blockEquiv_inl_val (i : Fin (r + 1)) :
    ((blockEquiv r t (Sum.inl i) : Fin (r + t + 2)) : ℕ) = i := rfl

@[simp] theorem blockEquiv_inr_val (j : Fin (t + 1)) :
    ((blockEquiv r t (Sum.inr j) : Fin (r + t + 2)) : ℕ) = r + 1 + j := rfl

@[simp] theorem swapBlockEquiv_inl_val (j : Fin (t + 1)) :
    ((swapBlockEquiv r t (Sum.inl j) : Fin (r + t + 2)) : ℕ) = j := rfl

@[simp] theorem swapBlockEquiv_inr_val (i : Fin (r + 1)) :
    ((swapBlockEquiv r t (Sum.inr i) : Fin (r + t + 2)) : ℕ) = t + 1 + i := rfl

theorem blockShape_index_zero (a : Fin (r + 1)) :
    (blockShape r t).index (0 : Fin 2) a = blockEquiv r t (Sum.inl a) := by
  apply Fin.ext
  change ((Shahidi.twoBlocks (r + 1) (t + 1) (Nat.succ_pos r) (Nat.succ_pos t)).index 0 a).val = a.val
  rw [Shahidi.twoBlocks_index_first]
  rfl

theorem blockShape_index_one (b : Fin (t + 1)) :
    (blockShape r t).index (1 : Fin 2) b = blockEquiv r t (Sum.inr b) := by
  apply Fin.ext
  change ((Shahidi.twoBlocks (r + 1) (t + 1) (Nat.succ_pos r) (Nat.succ_pos t)).index 1 b).val =
    r + 1 + b.val
  rw [Shahidi.twoBlocks_index_second]
  rfl

/-- A sum over `Fin (r + t + 2)` splits into the sums over the two blocks. -/
theorem sum_blockEquiv {M : Type*} [AddCommMonoid M] (f : Fin (r + t + 2) → M) :
    ∑ p, f p = ∑ i, f (blockEquiv r t (Sum.inl i)) + ∑ j, f (blockEquiv r t (Sum.inr j)) := by
  rw [← (blockEquiv r t).sum_comp, Fintype.sum_sum_type]

/-- A product over `Fin (r + t + 2)` splits into the products over the two blocks. -/
theorem prod_blockEquiv {M : Type*} [CommMonoid M] (f : Fin (r + t + 2) → M) :
    ∏ p, f p = (∏ i, f (blockEquiv r t (Sum.inl i))) * ∏ j, f (blockEquiv r t (Sum.inr j)) := by
  rw [← (blockEquiv r t).prod_comp, Fintype.prod_sum_type]

/-! ### Levi embedding and parabolic in block coordinates -/

/-- The first block of a Levi element. -/
abbrev levi₁ (m : (blockShape r t).Levi K) : GeneralLinear (r + 1) K := m (0 : Fin 2)

/-- The second block of a Levi element. -/
abbrev levi₂ (m : (blockShape r t).Levi K) : GeneralLinear (t + 1) K := m (1 : Fin 2)

omit [RCLike K] in
theorem eq_of_submatrix_eq {ι κ : Type*} {M N : Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) K}
    (e : ι ≃ Fin (r + t + 2)) (e' : κ ≃ Fin (r + t + 2)) (h : M.submatrix e e' = N.submatrix e e') :
    M = N := by
  ext p q
  have := congrFun (congrFun h (e.symm p)) (e'.symm q)
  simpa using this

theorem leviEmbedding_submatrix (m : (blockShape r t).Levi K) :
    (((blockShape r t).leviEmbedding K m : GeneralLinear (r + t + 2) K) :
        Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) K).submatrix (blockEquiv r t) (blockEquiv r t) =
      fromBlocks (levi₁ m : Matrix (Fin (r + 1)) (Fin (r + 1)) K) 0 0
        (levi₂ m : Matrix (Fin (t + 1)) (Fin (t + 1)) K) := by
  ext p q
  rcases p with a | a <;> rcases q with b | b
  · change (blockShape r t).leviEmbedding K m (blockEquiv r t (Sum.inl a))
      (blockEquiv r t (Sum.inl b)) = _
    rw [← blockShape_index_zero, ← blockShape_index_zero,
      GeneralLinear.BlockShape.leviEmbedding_apply_same]
    rfl
  · change (blockShape r t).leviEmbedding K m (blockEquiv r t (Sum.inl a))
      (blockEquiv r t (Sum.inr b)) = _
    rw [← blockShape_index_zero, ← blockShape_index_one,
      GeneralLinear.BlockShape.leviEmbedding_apply_ne _ _ _ _ _
        (by change (0 : Fin 2) ≠ 1; decide)]
    rfl
  · change (blockShape r t).leviEmbedding K m (blockEquiv r t (Sum.inr a))
      (blockEquiv r t (Sum.inl b)) = _
    rw [← blockShape_index_zero, ← blockShape_index_one,
      GeneralLinear.BlockShape.leviEmbedding_apply_ne _ _ _ _ _
        (by change (1 : Fin 2) ≠ 0; decide)]
    rfl
  · change (blockShape r t).leviEmbedding K m (blockEquiv r t (Sum.inr a))
      (blockEquiv r t (Sum.inr b)) = _
    rw [← blockShape_index_one, ← blockShape_index_one,
      GeneralLinear.BlockShape.leviEmbedding_apply_same]
    rfl

theorem leviEmbedding_val (m : (blockShape r t).Levi K) :
    (((blockShape r t).leviEmbedding K m : GeneralLinear (r + t + 2) K) :
        Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) K) =
      (fromBlocks (levi₁ m : Matrix (Fin (r + 1)) (Fin (r + 1)) K) 0 0
        (levi₂ m : Matrix (Fin (t + 1)) (Fin (t + 1)) K)).submatrix (blockEquiv r t).symm
          (blockEquiv r t).symm := by
  rw [← leviEmbedding_submatrix m, submatrix_submatrix]
  simp

theorem mem_parabolic_iff (g : GeneralLinear (r + t + 2) K) :
    g ∈ (blockShape r t).parabolic K ↔
      ∀ (i : Fin (t + 1)) (j : Fin (r + 1)),
        g (blockEquiv r t (Sum.inr i)) (blockEquiv r t (Sum.inl j)) = 0 := by
  rw [GeneralLinear.BlockShape.mem_parabolic_iff]
  constructor
  · intro h i j
    have := h (1 : Fin 2) (0 : Fin 2) i j (by change (0 : Fin 2) < 1; decide)
    rwa [blockShape_index_one, blockShape_index_zero] at this
  · intro h i j a b hji
    fin_cases i <;> fin_cases j
    · exact False.elim ((lt_irrefl _) hji)
    · exact False.elim (by simp at hji)
    · change g ((blockShape r t).index (1 : Fin 2) a) ((blockShape r t).index (0 : Fin 2) b) = 0
      rw [blockShape_index_one, blockShape_index_zero]
      exact h a b
    · exact False.elim ((lt_irrefl _) hji)

/-- An element of the parabolic in block coordinates. -/
theorem parabolic_submatrix (p : (blockShape r t).parabolic K) :
    ((p.val : GeneralLinear (r + t + 2) K) :
        Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) K).submatrix (blockEquiv r t) (blockEquiv r t) =
      fromBlocks (levi₁ ((blockShape r t).leviProjection K p) : Matrix (Fin (r + 1)) (Fin (r + 1)) K)
        (toBlocks₁₂ (((p.val : GeneralLinear (r + t + 2) K) :
          Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) K).submatrix (blockEquiv r t)
            (blockEquiv r t))) 0
        (levi₂ ((blockShape r t).leviProjection K p) : Matrix (Fin (t + 1)) (Fin (t + 1)) K) := by
  conv_lhs => rw [← fromBlocks_toBlocks (((p.val : GeneralLinear (r + t + 2) K) :
    Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) K).submatrix (blockEquiv r t) (blockEquiv r t))]
  congr 1
  all_goals ext a b
  all_goals first
    | exact (mem_parabolic_iff p.val).mp p.2 a b
    | (change _ = p.val ((blockShape r t).index (0 : Fin 2) a)
          ((blockShape r t).index (0 : Fin 2) b)
       rw [blockShape_index_zero, blockShape_index_zero]
       rfl)

/-- The determinant of an element of the parabolic is the product of its diagonal block
determinants. -/
theorem det_parabolic (p : (blockShape r t).parabolic K) :
    ((p.val : GeneralLinear (r + t + 2) K) : Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) K).det =
      (levi₁ ((blockShape r t).leviProjection K p) : Matrix (Fin (r + 1)) (Fin (r + 1)) K).det *
        (levi₂ ((blockShape r t).leviProjection K p) : Matrix (Fin (t + 1)) (Fin (t + 1)) K).det := by
  rw [← det_submatrix_equiv_self (blockEquiv r t), parabolic_submatrix, det_fromBlocks_zero₂₁]

/-! ### The open cell in block coordinates -/

/-- `w = [[0, I_(r+1)], [I_(t+1), 0]]`, rows in the `(r + 1, t + 1)` and columns in the
`(t + 1, r + 1)` coordinates. -/
theorem openCellWeyl_submatrix :
    ((openCellWeyl K r t : GeneralLinear (r + t + 2) K) :
        Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) K).submatrix (blockEquiv r t)
          (swapBlockEquiv r t) =
      fromBlocks (0 : Matrix (Fin (r + 1)) (Fin (t + 1)) K) 1 1 0 := by
  ext p q
  rcases p with a | a <;> rcases q with b | b
  · change Shahidi.blockWeyl (r + 1) (t + 1) K (a.castAdd (t + 1))
      (Fin.cast (Nat.add_comm (t + 1) (r + 1)) (b.castAdd (r + 1))) = 0
    exact Shahidi.blockWeyl_top_left (r + 1) (t + 1) K a b
  · change Shahidi.blockWeyl (r + 1) (t + 1) K (a.castAdd (t + 1))
      (Fin.cast (Nat.add_comm (t + 1) (r + 1)) (b.natAdd (t + 1))) = (1 : Matrix _ _ K) a b
    rw [Shahidi.blockWeyl_top_right, one_apply]
  · change Shahidi.blockWeyl (r + 1) (t + 1) K (a.natAdd (r + 1))
      (Fin.cast (Nat.add_comm (t + 1) (r + 1)) (b.castAdd (r + 1))) = (1 : Matrix _ _ K) a b
    rw [Shahidi.blockWeyl_bottom_left, one_apply]
  · change Shahidi.blockWeyl (r + 1) (t + 1) K (a.natAdd (r + 1))
      (Fin.cast (Nat.add_comm (t + 1) (r + 1)) (b.natAdd (t + 1))) = 0
    exact Shahidi.blockWeyl_bottom_right (r + 1) (t + 1) K a b

theorem openCellWeyl_val :
    ((openCellWeyl K r t : GeneralLinear (r + t + 2) K) :
        Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) K) =
      (fromBlocks (0 : Matrix (Fin (r + 1)) (Fin (t + 1)) K) 1 1 0).submatrix
        (blockEquiv r t).symm (swapBlockEquiv r t).symm := by
  rw [← openCellWeyl_submatrix, submatrix_submatrix]
  simp

/-- `u'(X) = [[I_(t+1), X], [0, I_(r+1)]]` in the `(t + 1, r + 1)` coordinates. -/
theorem openCellUnipotent_val (X : Matrix (Fin (t + 1)) (Fin (r + 1)) K) :
    ((openCellUnipotent K r t X : GeneralLinear (r + t + 2) K) :
        Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) K) =
      (fromBlocks 1 X 0 1).submatrix (swapBlockEquiv r t).symm (swapBlockEquiv r t).symm := by
  ext p q
  rfl

theorem openCellUnipotent_submatrix (X : Matrix (Fin (t + 1)) (Fin (r + 1)) K) :
    ((openCellUnipotent K r t X : GeneralLinear (r + t + 2) K) :
        Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) K).submatrix (swapBlockEquiv r t)
          (swapBlockEquiv r t) =
      fromBlocks 1 X 0 1 := by
  rw [openCellUnipotent_val, submatrix_submatrix]
  simp

/-- `w u'(X) = [[0, I_(r+1)], [I_(t+1), X]]`. -/
theorem openCell_submatrix (X : Matrix (Fin (t + 1)) (Fin (r + 1)) K) :
    ((openCellWeyl K r t * openCellUnipotent K r t X : GeneralLinear (r + t + 2) K) :
        Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) K).submatrix (blockEquiv r t)
          (swapBlockEquiv r t) =
      fromBlocks (0 : Matrix (Fin (r + 1)) (Fin (t + 1)) K) 1 1 X := by
  rw [Units.val_mul, submatrix_mul _ _ _ (swapBlockEquiv r t) _ (swapBlockEquiv r t).bijective,
    openCellWeyl_submatrix, openCellUnipotent_submatrix, fromBlocks_multiply]
  simp

/-- The lower block unipotent element `n̄(X) = [[I_(r+1), 0], [X, I_(t+1)]]`. -/
def lowerUnipotent (X : Matrix (Fin (t + 1)) (Fin (r + 1)) K) : GeneralLinear (r + t + 2) K :=
  GeneralLinear.reindex (blockEquiv r t)
    { val := fromBlocks 1 0 X 1
      inv := fromBlocks 1 0 (-X) 1
      val_inv := by simp [fromBlocks_multiply, fromBlocks_one]
      inv_val := by simp [fromBlocks_multiply, fromBlocks_one] }

theorem lowerUnipotent_submatrix (X : Matrix (Fin (t + 1)) (Fin (r + 1)) K) :
    ((lowerUnipotent X : GeneralLinear (r + t + 2) K) :
        Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) K).submatrix (blockEquiv r t)
          (blockEquiv r t) = fromBlocks 1 0 X 1 := by
  ext p q
  change (fromBlocks 1 0 X 1 : Matrix (Fin (r + 1) ⊕ Fin (t + 1)) (Fin (r + 1) ⊕ Fin (t + 1)) K)
    ((blockEquiv r t).symm (blockEquiv r t p)) ((blockEquiv r t).symm (blockEquiv r t q)) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- Shahidi's identity `w u'(X) = n̄(X) w`. -/
theorem openCellWeyl_mul_openCellUnipotent (X : Matrix (Fin (t + 1)) (Fin (r + 1)) K) :
    openCellWeyl K r t * openCellUnipotent K r t X = lowerUnipotent X * openCellWeyl K r t := by
  apply Units.ext
  apply eq_of_submatrix_eq (blockEquiv r t) (swapBlockEquiv r t)
  rw [openCell_submatrix, Units.val_mul,
    submatrix_mul _ _ _ (blockEquiv r t) _ (blockEquiv r t).bijective,
    lowerUnipotent_submatrix, openCellWeyl_submatrix, fromBlocks_multiply]
  simp

/-! ### The Levi part of the open cell -/

theorem unitary_submatrix_mul_conjTranspose {k : GeneralLinear (r + t + 2) K}
    (hk : k ∈ Archimedean.unitaryCompact K (r + t + 2)) :
    ((k : Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) K).submatrix (blockEquiv r t)
        (swapBlockEquiv r t)) *
      ((k : Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) K).submatrix (blockEquiv r t)
        (swapBlockEquiv r t))ᴴ = 1 := by
  have hk' : (k : Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) K) *
      star (k : Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) K) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp hk
  rw [conjTranspose_submatrix, submatrix_mul_equiv, ← star_eq_conjTranspose, hk',
    submatrix_one_equiv]

theorem norm_det_unitary {k : GeneralLinear (r + t + 2) K}
    (hk : k ∈ Archimedean.unitaryCompact K (r + t + 2)) :
    ‖(k : Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) K).det‖ = 1 := by
  have hk' : (k : Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) K) *
      star (k : Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) K) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp hk
  have h := congrArg Matrix.det hk'
  rw [det_mul, star_eq_conjTranspose, det_conjTranspose, det_one, RCLike.star_def,
    RCLike.mul_conj] at h
  have h' : ‖(k : Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) K).det‖ ^ 2 = 1 := by
    exact_mod_cast h
  have hn := norm_nonneg (k : Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) K).det
  nlinarith [h']

theorem norm_det_openCell (X : Matrix (Fin (t + 1)) (Fin (r + 1)) K) :
    ‖((openCellWeyl K r t * openCellUnipotent K r t X : GeneralLinear (r + t + 2) K) :
      Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) K).det‖ = 1 := by
  have hw : ((openCellWeyl K r t : GeneralLinear (r + t + 2) K) :
      Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) K) *
        star ((openCellWeyl K r t : GeneralLinear (r + t + 2) K) :
          Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) K) = 1 := by
    rw [openCellWeyl_val, star_eq_conjTranspose, conjTranspose_submatrix, submatrix_mul_equiv,
      fromBlocks_conjTranspose, fromBlocks_multiply]
    simp only [conjTranspose_zero, conjTranspose_one, Matrix.mul_zero, Matrix.mul_one, zero_add,
      add_zero]
    rw [fromBlocks_one, submatrix_one_equiv]
  have hdw : ‖((openCellWeyl K r t : GeneralLinear (r + t + 2) K) :
      Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) K).det‖ = 1 :=
    norm_det_unitary (k := openCellWeyl K r t) (Matrix.mem_unitaryGroup_iff.mpr hw)
  have hdu : ((openCellUnipotent K r t X : GeneralLinear (r + t + 2) K) :
      Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) K).det = 1 := by
    rw [← det_submatrix_equiv_self (swapBlockEquiv r t), openCellUnipotent_submatrix,
      det_fromBlocks_zero₂₁, det_one, det_one, one_mul]
  rw [Units.val_mul, det_mul, hdu, mul_one, hdw]

variable {X : Matrix (Fin (t + 1)) (Fin (r + 1)) K} {p : (blockShape r t).parabolic K}
  {k : GeneralLinear (r + t + 2) K}

/-- If `w u'(X) = p k` with `p ∈ P` and `k` unitary, the second diagonal block `m₂` of `p`
satisfies `m₂ m₂* = I + X X*`. -/
theorem levi_one_mul_conjTranspose (hk : k ∈ Archimedean.unitaryCompact K (r + t + 2))
    (hpk : p.val * k = openCellWeyl K r t * openCellUnipotent K r t X) :
    (levi₂ ((blockShape r t).leviProjection K p) : Matrix (Fin (t + 1)) (Fin (t + 1)) K) *
        (levi₂ ((blockShape r t).leviProjection K p) : Matrix (Fin (t + 1)) (Fin (t + 1)) K)ᴴ =
      1 + X * Xᴴ := by
  set D := (levi₂ ((blockShape r t).leviProjection K p) : Matrix (Fin (t + 1)) (Fin (t + 1)) K)
  have hprod := congrArg (fun g : GeneralLinear (r + t + 2) K =>
    (g : Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) K).submatrix (blockEquiv r t)
      (swapBlockEquiv r t)) hpk
  rw [openCell_submatrix, Units.val_mul,
    submatrix_mul _ _ _ (blockEquiv r t) _ (blockEquiv r t).bijective, parabolic_submatrix] at hprod
  have hu := unitary_submatrix_mul_conjTranspose hk
  generalize (k : Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) K).submatrix (blockEquiv r t)
    (swapBlockEquiv r t) = κ at hprod hu
  rw [← fromBlocks_toBlocks κ, fromBlocks_multiply] at hprod
  obtain ⟨-, -, h₂₁, h₂₂⟩ := fromBlocks_inj.mp hprod
  simp only [Matrix.zero_mul, zero_add] at h₂₁ h₂₂
  rw [← fromBlocks_toBlocks κ, fromBlocks_conjTranspose, fromBlocks_multiply] at hu
  rw [← fromBlocks_one] at hu
  obtain ⟨-, -, -, hu₂₂⟩ := fromBlocks_inj.mp hu
  calc D * Dᴴ = D * (κ.toBlocks₂₁ * κ.toBlocks₂₁ᴴ + κ.toBlocks₂₂ * κ.toBlocks₂₂ᴴ) * Dᴴ := by
        rw [hu₂₂, Matrix.mul_one]
    _ = (D * κ.toBlocks₂₁) * (D * κ.toBlocks₂₁)ᴴ + (D * κ.toBlocks₂₂) * (D * κ.toBlocks₂₂)ᴴ := by
        simp only [conjTranspose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = 1 + X * Xᴴ := by rw [h₂₁, h₂₂, conjTranspose_one, Matrix.mul_one]

/-- The two diagonal blocks of `p` have reciprocal determinant norms. -/
theorem norm_det_levi_mul (hk : k ∈ Archimedean.unitaryCompact K (r + t + 2))
    (hpk : p.val * k = openCellWeyl K r t * openCellUnipotent K r t X) :
    ‖(levi₁ ((blockShape r t).leviProjection K p) : Matrix (Fin (r + 1)) (Fin (r + 1)) K).det‖ *
      ‖(levi₂ ((blockShape r t).leviProjection K p) : Matrix (Fin (t + 1)) (Fin (t + 1)) K).det‖ = 1 := by
  have h := congrArg (fun g : GeneralLinear (r + t + 2) K =>
    ‖(g : Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) K).det‖) hpk
  rw [norm_det_openCell, Units.val_mul, det_mul, norm_mul, norm_det_unitary hk, mul_one,
    det_parabolic, norm_mul] at h
  exact h

/-- `‖det m₂‖² = ‖det(I + X X*)‖`. -/
theorem norm_det_levi_one_sq (hk : k ∈ Archimedean.unitaryCompact K (r + t + 2))
    (hpk : p.val * k = openCellWeyl K r t * openCellUnipotent K r t X) :
    ‖(levi₂ ((blockShape r t).leviProjection K p) : Matrix (Fin (t + 1)) (Fin (t + 1)) K).det‖ ^ 2 =
      ‖(1 + X * Xᴴ).det‖ := by
  rw [← levi_one_mul_conjTranspose hk hpk, det_mul, det_conjTranspose, RCLike.star_def,
    RCLike.mul_conj]
  simp

/-- The modulus of the Levi part of `p` is `‖det m₂‖^(-[K:ℝ] N)`. -/
theorem leviModulus_openCell (hk : k ∈ Archimedean.unitaryCompact K (r + t + 2))
    (hpk : p.val * k = openCellWeyl K r t * openCellUnipotent K r t X) :
    leviModulus K r t ((blockShape r t).leviProjection K p) =
      (‖(levi₂ ((blockShape r t).leviProjection K p) : Matrix (Fin (t + 1)) (Fin (t + 1)) K).det‖ ^
        ((r + t + 2) * Module.finrank ℝ K))⁻¹ := by
  have h := norm_det_levi_mul hk hpk
  set a := ‖(levi₁ ((blockShape r t).leviProjection K p) : Matrix (Fin (r + 1)) (Fin (r + 1)) K).det‖
  set b := ‖(levi₂ ((blockShape r t).leviProjection K p) : Matrix (Fin (t + 1)) (Fin (t + 1)) K).det‖
  have hb : b ≠ 0 := by
    intro hb
    rw [hb, mul_zero] at h
    exact zero_ne_one h
  have ha : a = b⁻¹ := eq_inv_of_mul_eq_one_left h
  unfold leviModulus normalizedAbs
  change (a ^ Module.finrank ℝ K) ^ (t + 1) / (b ^ Module.finrank ℝ K) ^ (r + 1) = _
  rw [ha, inv_pow, inv_pow, ← pow_mul, ← pow_mul, div_eq_mul_inv, ← mul_inv, ← pow_add]
  congr 2
  ring

/-! ### A lower bound for `det(I + X X*)` -/

private theorem one_add_sum_le_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    1 + ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 + f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hs : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg fun i _ => hf i
    nlinarith [hf a]

/-- `det(I + X X*) ≥ 1 + ∑ ‖X_ij‖²`. -/
theorem one_add_sum_norm_sq_le_det (X : Matrix (Fin (t + 1)) (Fin (r + 1)) K) :
    1 + ∑ i, ∑ j, ‖X i j‖ ^ 2 ≤ ‖(1 + X * Xᴴ).det‖ := by
  have hA : (X * Xᴴ).PosSemidef := posSemidef_self_mul_conjTranspose X
  have hH := hA.1
  set U := hH.eigenvectorUnitary
  set d := hH.eigenvalues
  have hspec := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  have hU : (U : Matrix (Fin (t + 1)) (Fin (t + 1)) K) *
      star (U : Matrix (Fin (t + 1)) (Fin (t + 1)) K) = 1 :=
    Unitary.mul_star_self_of_mem U.2
  have h1 : 1 + X * Xᴴ = (U : Matrix (Fin (t + 1)) (Fin (t + 1)) K) *
      (1 + Matrix.diagonal (RCLike.ofReal ∘ d : Fin (t + 1) → K)) *
        star (U : Matrix (Fin (t + 1)) (Fin (t + 1)) K) := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hU, ← hspec]
  have hdetU : (U : Matrix (Fin (t + 1)) (Fin (t + 1)) K).det *
      (star (U : Matrix (Fin (t + 1)) (Fin (t + 1)) K)).det = 1 := by
    rw [← det_mul, hU, det_one]
  have hdet : (1 + X * Xᴴ).det = ∏ i, ((1 + d i : ℝ) : K) := by
    rw [h1, det_mul, det_mul, mul_comm (det (U : Matrix (Fin (t + 1)) (Fin (t + 1)) K)), mul_assoc,
      hdetU, mul_one, ← Matrix.diagonal_one, Matrix.diagonal_add, det_diagonal]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp
  have hd : ∀ i, 0 ≤ d i := hA.eigenvalues_nonneg
  have htrace : ∑ i, d i = ∑ i, ∑ j, ‖X i j‖ ^ 2 := by
    have ht := hH.trace_eq_sum_eigenvalues
    have ht' : (X * Xᴴ).trace = ((∑ i, ∑ j, ‖X i j‖ ^ 2 : ℝ) : K) := by
      simp only [trace, diag, mul_apply, conjTranspose_apply, RCLike.mul_conj, RCLike.star_def]
      push_cast
      rfl
    rw [ht'] at ht
    have := congrArg RCLike.re ht
    simp only [RCLike.ofReal_re, map_sum] at this
    exact this.symm
  rw [hdet, ← RCLike.ofReal_prod, RCLike.norm_ofReal,
    abs_of_nonneg (Finset.prod_nonneg fun i _ => by linarith [hd i]), ← htrace]
  exact one_add_sum_le_prod _ _ hd

end Langlands.Global.CuspidalPairEisenstein.LocalJacquet.OpenCell
