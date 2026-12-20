import Langlands.Endoscopy.Real.ProductCMImage

/-! # Determinant and parity for sums of unequal blocks -/

noncomputable section
set_option autoImplicit false
open scoped Classical Matrix

namespace Langlands.Endoscopy.Real.ProductGlobalization

open _root_.Matrix Parameter

universe u
variable {I : Type} [Fintype I] [DecidableEq I] {d : I → ℕ} {N : ℕ}

namespace Blocks

/-- Move one selected block to the beginning of the list of coordinates. -/
def first (d : I → ℕ) (i : I) : Fin (d i) ⊕ {x : Σ k, Fin (d k) // x.1 ≠ i} ≃
    Σ k, Fin (d k) :=
  (Equiv.sumCongr (Equiv.sigmaSubtype (β := fun k => Fin (d k)) i).symm
    (Equiv.refl _)).trans (Equiv.sumCompl (fun x : Σ k, Fin (d k) => x.1 = i))

variable {R : Type*} [CommRing R]

private theorem det_oneBlock (M : ∀ i, Matrix (Fin (d i)) (Fin (d i)) R) (i : I) :
    (blockDiagonal' (fun k => if k = i then M k else 1)).det = (M i).det := by
  let D := fun k => if k = i then M k else 1
  let A := blockDiagonal' D
  have he : A.submatrix (first d i) (first d i) = fromBlocks (M i) 0 0 1 := by
    ext x y
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        change blockDiagonal' D ⟨i,x⟩ ⟨i,y⟩ = M i x y
        rw [blockDiagonal'_apply_eq]
        simp [D]
      | inr y =>
        exact blockDiagonal'_apply_ne D x y.1.2 (Ne.symm y.2)
    | inr x =>
      cases y with
      | inl y => exact blockDiagonal'_apply_ne D x.1.2 y x.2
      | inr y =>
        change blockDiagonal' D x.1 y.1 = (1 : Matrix {z : Σ k, Fin (d k) // z.1 ≠ i} _ R) x y
        have h : blockDiagonal' D x.1 y.1 =
            blockDiagonal' (1 : ∀ k, Matrix (Fin (d k)) (Fin (d k)) R) x.1 y.1 := by
          simp only [blockDiagonal'_apply, D, ite_eq_right x.2, Pi.one_apply]
        rw [h, blockDiagonal'_one, Matrix.one_apply, Matrix.one_apply]
        simp [Subtype.val_inj]
  rw [← det_submatrix_equiv_self (first d i), show _ = _ from he, det_fromBlocks_zero₂₁,
    det_one, mul_one]

theorem det (M : ∀ i, Matrix (Fin (d i)) (Fin (d i)) R) :
    (blockDiagonal' M).det = ∏ i, (M i).det := by
  have h (s : Finset I) : (blockDiagonal' (fun k => if k ∈ s then M k else 1)).det =
      ∏ i ∈ s, (M i).det := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, ↓reduceIte, Finset.prod_empty]
      exact (congrArg Matrix.det (blockDiagonal'_one (m' := fun k => Fin (d k)))).trans det_one
    | @insert i s hi ih =>
      have he : (fun k => if k ∈ insert i s then M k else 1) =
          fun k => (if k = i then M k else 1) * (if k ∈ s then M k else 1) := by
        funext k
        by_cases hk : k = i
        · subst k; simp [hi]
        · simp [hk]
      rw [he, blockDiagonal'_mul, Matrix.det_mul, det_oneBlock, ih, Finset.prod_insert hi]
  simpa using h Finset.univ

/-- Reindex the block diagonal in both variables by one enumeration. -/
def matrix (e : Fin N ≃ Σ i, Fin (d i))
    (M : ∀ i, Matrix (Fin (d i)) (Fin (d i)) R) : Matrix (Fin N) (Fin N) R :=
  (blockDiagonal' M).submatrix e e

variable (e : Fin N ≃ Σ i, Fin (d i))

theorem matrix_det (M : ∀ i, Matrix (Fin (d i)) (Fin (d i)) R) :
    (matrix e M).det = ∏ i, (M i).det := by
  rw [matrix, det_submatrix_equiv_self, det]

theorem matrix_mul (M L : ∀ i, Matrix (Fin (d i)) (Fin (d i)) R) :
    matrix e M * matrix e L = matrix e (fun i => M i * L i) := by
  rw [matrix, matrix, matrix, blockDiagonal'_mul, submatrix_mul_equiv]

omit [Fintype I] in
theorem matrix_transpose (M : ∀ i, Matrix (Fin (d i)) (Fin (d i)) R) :
    (matrix e M)ᵀ = matrix e (fun i => (M i)ᵀ) := by
  rw [matrix, matrix, transpose_submatrix, blockDiagonal'_transpose]

omit [Fintype I] in
theorem matrix_smul (c : R) (M : ∀ i, Matrix (Fin (d i)) (Fin (d i)) R) :
    c • matrix e M = matrix e (fun i => c • M i) := by
  unfold matrix
  change _ = (blockDiagonal' (c • M)).submatrix e e
  rw [blockDiagonal'_smul]
  rfl

/-- The common sign passes to the orthogonal sum, including the empty sum. -/
theorem parity {Γ : Type u} [Group Γ] (D : ConjugationData Γ)
    (ρ : ∀ i, Γ →* GL (Fin (d i)) ℂ) (σ : Γ →* GL (Fin N) ℂ)
    {ε : ℂ} (hε : ε = 1 ∨ ε = -1) (hp : ∀ i, HasParity D (ρ i) ε)
    (hσ : ∀ g, (σ g).val = matrix e (fun i => (ρ i g).val)) :
    HasParity D σ ε := by
  choose A hi ht using fun i => ((parityMatrix _ _ _ _ _).mp (hp i)).2
  let B := matrix e (fun i => (A i).val)
  have hn : B.det ≠ 0 := by
    unfold B
    rw [matrix_det]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => (A i).det_ne_zero
  apply (parityMatrix _ _ _ _ _).mpr
  refine ⟨hε, GeneralLinearGroup.mkOfDetNeZero B hn, ?_, ?_⟩
  · intro g
    change (σ (D.c g)).valᵀ * B * (σ g).val = B
    unfold B
    rw [hσ, hσ, matrix_transpose, matrix_mul, matrix_mul]
    exact congrArg (matrix e) (funext fun i => hi i g)
  · change Bᵀ = ε • (B * (σ D.d).val)
    unfold B
    rw [hσ, matrix_transpose, matrix_mul, matrix_smul]
    exact congrArg (matrix e) (funext ht)

end Blocks

end Langlands.Endoscopy.Real.ProductGlobalization
