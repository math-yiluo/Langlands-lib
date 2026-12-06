import Langlands.Shimura.Unitary.Signature
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-! # Two-index blocks in signature matrix algebras -/

noncomputable section

open Matrix

set_option autoImplicit false

namespace Langlands.Shimura

variable {n : ℕ}

/-- The two chosen indices, as a two-element subtype. -/
def pairIndexEquiv (i j : Fin n) (h : i ≠ j) : Fin 2 ≃ {k : Fin n // k = i ∨ k = j} where
  toFun a := if a = 0 then ⟨i, Or.inl rfl⟩ else ⟨j, Or.inr rfl⟩
  invFun k := if k.val = i then 0 else 1
  left_inv a := by fin_cases a <;> simp [h.symm]
  right_inv k := by
    rcases k with ⟨k, rfl | rfl⟩
    · simp
    · simp [h.symm]

/-- The splitting of the indices into the chosen pair and its complement. -/
def pairSplit (i j : Fin n) (h : i ≠ j) :
    Fin 2 ⊕ {k : Fin n // ¬(k = i ∨ k = j)} ≃ Fin n :=
  (Equiv.sumCongr (pairIndexEquiv i j h) (Equiv.refl _)).trans (Equiv.sumCompl _)

@[simp] theorem pairSplit_inl_zero (i j : Fin n) (h : i ≠ j) :
    pairSplit i j h (Sum.inl 0) = i := by
  simp [pairSplit, pairIndexEquiv]

@[simp] theorem pairSplit_inl_one (i j : Fin n) (h : i ≠ j) :
    pairSplit i j h (Sum.inl 1) = j := by
  simp [pairSplit, pairIndexEquiv]

@[simp] theorem pairSplit_inr (i j : Fin n) (h : i ≠ j) (k : {k : Fin n // ¬(k = i ∨ k = j)}) :
    pairSplit i j h (Sum.inr k) = k.val := by
  simp [pairSplit]

/-- The matrix with the `2 × 2` block `B` on the rows and columns `i, j` and the
diagonal entries of `u` at the other indices. -/
def pairBlock (i j : Fin n) (h : i ≠ j) (B : Matrix (Fin 2) (Fin 2) ℂ) (u : Fin n → ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  (fromBlocks B 0 0 (diagonal fun k : {k : Fin n // ¬(k = i ∨ k = j)} => u k.val)).submatrix
    (pairSplit i j h).symm (pairSplit i j h).symm

variable (i j : Fin n) (h : i ≠ j)

theorem eq_of_submatrix_pairSplit {X Y : Matrix (Fin n) (Fin n) ℂ}
    (hXY : X.submatrix (pairSplit i j h) (pairSplit i j h) =
      Y.submatrix (pairSplit i j h) (pairSplit i j h)) : X = Y := by
  have := congrArg (fun Z => Z.submatrix (pairSplit i j h).symm (pairSplit i j h).symm) hXY
  simpa using this

theorem pairBlock_submatrix (B : Matrix (Fin 2) (Fin 2) ℂ) (u : Fin n → ℂ) :
    (pairBlock i j h B u).submatrix (pairSplit i j h) (pairSplit i j h) =
      fromBlocks B 0 0 (diagonal fun k : {k : Fin n // ¬(k = i ∨ k = j)} => u k.val) := by
  simp [pairBlock]

theorem pairBlock_mul (B B' : Matrix (Fin 2) (Fin 2) ℂ) (u u' : Fin n → ℂ) :
    pairBlock i j h B u * pairBlock i j h B' u' = pairBlock i j h (B * B') (u * u') := by
  rw [pairBlock, pairBlock, submatrix_mul_equiv, fromBlocks_multiply, pairBlock]
  simp [diagonal_mul_diagonal]

theorem pairBlock_one : pairBlock i j h 1 1 = 1 := by
  rw [pairBlock, show (diagonal fun k : {k : Fin n // ¬(k = i ∨ k = j)} => (1 : Fin n → ℂ) k.val) = 1
    from diagonal_one, fromBlocks_one, submatrix_one_equiv]

theorem pairBlock_add (B B' : Matrix (Fin 2) (Fin 2) ℂ) (u u' : Fin n → ℂ) :
    pairBlock i j h (B + B') (u + u') = pairBlock i j h B u + pairBlock i j h B' u' := by
  ext k l
  simp only [pairBlock, submatrix_apply, Matrix.add_apply]
  generalize (pairSplit i j h).symm k = a
  generalize (pairSplit i j h).symm l = b
  rcases a with a | a <;> rcases b with b | b <;> simp [diagonal_apply]
  split_ifs <;> simp

theorem pairBlock_smul (c : ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ) (u : Fin n → ℂ) :
    pairBlock i j h (c • B) (c • u) = c • pairBlock i j h B u := by
  ext k l
  simp only [pairBlock, submatrix_apply, Matrix.smul_apply]
  generalize (pairSplit i j h).symm k = a
  generalize (pairSplit i j h).symm l = b
  rcases a with a | a <;> rcases b with b | b <;> simp [diagonal_apply]

/-- The block of a matrix on the rows and columns `i, j`. -/
def pairBlockPart (X : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  X.submatrix (pairSplit i j h ∘ Sum.inl) (pairSplit i j h ∘ Sum.inl)

@[simp] theorem pairBlockPart_pairBlock (B : Matrix (Fin 2) (Fin 2) ℂ) (u : Fin n → ℂ) :
    pairBlockPart i j h (pairBlock i j h B u) = B := by
  ext a b
  simp [pairBlockPart, pairBlock]

theorem pairBlockPart_one : pairBlockPart i j h (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  have h1 := pairBlockPart_pairBlock i j h 1 1
  rwa [pairBlock_one] at h1

theorem pairBlock_apply_of_not_mem (B : Matrix (Fin 2) (Fin 2) ℂ) (u : Fin n → ℂ) (k : Fin n)
    (hk : ¬(k = i ∨ k = j)) : pairBlock i j h B u k k = u k := by
  have hs : (pairSplit i j h).symm k = Sum.inr ⟨k, hk⟩ := by
    apply (pairSplit i j h).injective
    simp
  simp [pairBlock, hs]

/-- A diagonal matrix is the block matrix of its two diagonal entries at `i, j`. -/
theorem diagonal_eq_pairBlock (d : Fin n → ℂ) :
    diagonal d = pairBlock i j h (diagonal ![d i, d j]) d := by
  apply eq_of_submatrix_pairSplit i j h
  rw [pairBlock_submatrix, submatrix_diagonal_equiv]
  ext (a | a) (b | b)
  · fin_cases a <;> fin_cases b <;> simp [diagonal]
  · simp [diagonal]
  · simp [diagonal]
  · simp [diagonal, Subtype.ext_iff]

/-- A matrix commuting with a diagonal matrix whose only coincidence is at `i, j`
is a block matrix. -/
theorem eq_pairBlock_of_commute (X : Matrix (Fin n) (Fin n) ℂ) (a : Fin n → ℂ)
    (hX : X * diagonal a = diagonal a * X)
    (ha : ∀ k l, k ≠ l → a k = a l → (k = i ∨ k = j) ∧ (l = i ∨ l = j)) :
    X = pairBlock i j h (pairBlockPart i j h X) (fun k => X k k) := by
  have hzero (k l : Fin n) (hkl : k ≠ l) (hn : ¬((k = i ∨ k = j) ∧ (l = i ∨ l = j))) :
      X k l = 0 := by
    have hal : a k ≠ a l := fun he => hn (ha k l hkl he)
    have he := congrFun (congrFun hX k) l
    simp only [mul_diagonal, diagonal_mul] at he
    have : X k l * (a l - a k) = 0 := by rw [mul_sub, he]; ring
    rcases mul_eq_zero.mp this with h0 | h0
    · exact h0
    · exact absurd (sub_eq_zero.mp h0).symm hal
  apply eq_of_submatrix_pairSplit i j h
  rw [pairBlock_submatrix]
  ext (a | a) (b | b)
  · simp [pairBlockPart]
  · simp only [submatrix_apply, fromBlocks_apply₁₂, Matrix.zero_apply]
    apply hzero
    · intro he
      apply b.property
      rw [pairSplit_inr] at he
      rw [← he]
      fin_cases a <;> simp
    · rintro ⟨-, hb⟩
      exact b.property (by simpa using hb)
  · simp only [submatrix_apply, fromBlocks_apply₂₁, Matrix.zero_apply]
    apply hzero
    · intro he
      apply a.property
      rw [pairSplit_inr] at he
      rw [he]
      fin_cases b <;> simp
    · rintro ⟨ha', -⟩
      exact a.property (by simpa using ha')
  · simp only [submatrix_apply, fromBlocks_apply₂₂, pairSplit_inr, diagonal_apply]
    by_cases hab : a = b
    · subst hab
      simp
    · simp only [hab, ↓reduceIte]
      apply hzero
      · exact fun he => hab (Subtype.ext he)
      · rintro ⟨ha', -⟩
        exact a.property ha'

/-- The signature of the restricted form on the pair `i < j`, for a form whose
positive indices come first. -/
def pairSignature (r : ℕ) : ℕ :=
  (if i.val < r then 1 else 0) + (if j.val < r then 1 else 0)

theorem signatureMatrix_eq_pairBlock (r : ℕ) (hij : i < j) :
    signatureMatrix n r =
      pairBlock i j h (signatureMatrix 2 (pairSignature i j r))
        (fun k => if k.val < r then 1 else -1) := by
  rw [signatureMatrix, diagonal_eq_pairBlock i j h]
  congr 1
  have hij' : i.val < j.val := hij
  ext a b
  fin_cases a <;> fin_cases b
  all_goals
    by_cases hi : i.val < r <;> by_cases hj : j.val < r <;>
      simp [signatureMatrix, diagonal, pairSignature, hi, hj]
  all_goals omega

theorem signatureAdjoint_pairBlock (r : ℕ) (hij : i < j) (B : Matrix (Fin 2) (Fin 2) ℂ)
    (u : Fin n → ℂ) :
    signatureAdjoint n r (pairBlock i j h B u) =
      pairBlock i j h (signatureAdjoint 2 (pairSignature i j r) B) (star u) := by
  have hS := signatureMatrix_eq_pairBlock i j h r hij
  change signatureMatrix n r * (pairBlock i j h B u)ᴴ * signatureMatrix n r = _
  have hstar : (pairBlock i j h B u)ᴴ = pairBlock i j h Bᴴ (star u) := by
    rw [pairBlock, conjTranspose_submatrix, fromBlocks_conjTranspose, pairBlock]
    simp [diagonal_conjTranspose]
    rfl
  rw [hstar, hS, pairBlock_mul, pairBlock_mul]
  congr 1
  funext k
  simp only [Pi.mul_apply, Pi.star_apply]
  split_ifs <;> ring

/-- A matrix commuting with a diagonal matrix with distinct entries is diagonal. -/
theorem eq_diagonal_of_commute (X : Matrix (Fin n) (Fin n) ℂ) (a : Fin n → ℂ)
    (hX : X * diagonal a = diagonal a * X) (ha : Function.Injective a) :
    X = diagonal fun k => X k k := by
  ext k l
  by_cases hkl : k = l
  · subst hkl
    simp
  · rw [diagonal_apply_ne _ hkl]
    have he := congrFun (congrFun hX k) l
    simp only [mul_diagonal, diagonal_mul] at he
    have : X k l * (a l - a k) = 0 := by rw [mul_sub, he]; ring
    rcases mul_eq_zero.mp this with h0 | h0
    · exact h0
    · exact absurd (ha (sub_eq_zero.mp h0).symm) hkl

end Langlands.Shimura
