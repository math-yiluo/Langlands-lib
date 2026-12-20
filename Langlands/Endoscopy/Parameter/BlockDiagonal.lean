import Langlands.Endoscopy.Parameter.BlockSum

/-! # Diagonal blocks of a block-diagonal local parameter -/

noncomputable section
namespace Langlands.Endoscopy.Parameter
open Matrix LocalKind Polynomial

section Matrices
variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- Polynomials act blockwise on a block-diagonal matrix. -/
theorem aeval_fromBlocks_zero (A : Matrix n n ℂ) (D : Matrix m m ℂ) (p : ℂ[X]) :
    aeval (fromBlocks A 0 0 D) p = fromBlocks (aeval A p) 0 0 (aeval D p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, fromBlocks_add]
  | monomial k a =>
    simp only [aeval_monomial, fromBlocks_diagonal_pow, Algebra.algebraMap_eq_smul_one]
    rw [← fromBlocks_one, fromBlocks_smul, fromBlocks_multiply]
    simp

/-- Polynomials commute with conjugation by a unit. -/
theorem aeval_units_conj (u : (Matrix n n ℂ)ˣ) (P : Matrix n n ℂ) (p : ℂ[X]) :
    aeval ((u : Matrix n n ℂ) * P * (↑u⁻¹ : Matrix n n ℂ)) p =
      (u : Matrix n n ℂ) * aeval P p * (↑u⁻¹ : Matrix n n ℂ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, mul_add, add_mul]
  | monomial k a =>
    have hk : ((u : Matrix n n ℂ) * P * (↑u⁻¹ : Matrix n n ℂ)) ^ k =
        (u : Matrix n n ℂ) * P ^ k * (↑u⁻¹ : Matrix n n ℂ) := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ih, pow_succ]; simp [mul_assoc]
    simp only [aeval_monomial, hk, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      mul_smul_comm]

/-- A matrix is annihilated by the minimal polynomial of its linear map. -/
theorem aeval_minpoly_toLin' (P : Matrix n n ℂ) : aeval P (minpoly ℂ (toLin' P)) = 0 := by
  apply (Matrix.toLinAlgEquiv' : Matrix n n ℂ ≃ₐ[ℂ] _).injective
  rw [← aeval_algHom_apply, map_zero]
  exact minpoly.aeval ℂ (toLin' P)

/-- A matrix annihilated by a squarefree polynomial is semisimple. -/
theorem isSemisimple_toLin'_of_aeval {P : Matrix n n ℂ} {p : ℂ[X]} (hp : Squarefree p)
    (h : aeval P p = 0) : Module.End.IsSemisimple (toLin' P) := by
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero hp
  have := aeval_algHom_apply (Matrix.toLinAlgEquiv' : Matrix n n ℂ ≃ₐ[ℂ] _) P p
  rw [show toLin' P = Matrix.toLinAlgEquiv' P from rfl, this, h, map_zero]

omit [DecidableEq n] [DecidableEq m] in
/-- The upper-left block of a product whose left factor has zero upper-right block. -/
theorem toBlocks₁₁_mul_of_toBlocks₁₂ {M M' : Matrix (n ⊕ m) (n ⊕ m) ℂ}
    (h : M.toBlocks₁₂ = 0) : (M * M').toBlocks₁₁ = M.toBlocks₁₁ * M'.toBlocks₁₁ := by
  conv_lhs => rw [← fromBlocks_toBlocks M, ← fromBlocks_toBlocks M', h, fromBlocks_multiply]
  simp

end Matrices

variable {k : LocalKind} {W : Type*} [Group W] [TopologicalSpace W] {N N₁ N₂ : ℕ}

/-- The conjugate `g U g⁻¹`, read in the index set `Fin N₁ ⊕ Fin N₂` through `e`. -/
def blockRead (e : Fin N₁ ⊕ Fin N₂ ≃ Fin N) (g U : ComplexGL N) :
    Matrix (Fin N₁ ⊕ Fin N₂) (Fin N₁ ⊕ Fin N₂) ℂ :=
  reindexAlgEquiv ℂ ℂ e.symm ((g * U * g⁻¹ : ComplexGL N) : Matrix (Fin N) (Fin N) ℂ)

theorem blockRead_mul (e : Fin N₁ ⊕ Fin N₂ ≃ Fin N) (g U V : ComplexGL N) :
    blockRead e g (U * V) = blockRead e g U * blockRead e g V := by
  simp only [blockRead, ← map_mul, ← Units.val_mul]
  congr 2
  group

theorem blockRead_one (e : Fin N₁ ⊕ Fin N₂ ≃ Fin N) (g : ComplexGL N) :
    blockRead e g 1 = 1 := by
  simp [blockRead]

theorem blockRead_apply (e : Fin N₁ ⊕ Fin N₂ ≃ Fin N) (g U : ComplexGL N) (i j) :
    blockRead e g U i j = ((g * U * g⁻¹ : ComplexGL N) : Matrix (Fin N) (Fin N) ℂ) (e i) (e j) := by
  simp [blockRead, coe_reindexAlgEquiv, reindex_apply]

/-- Reading with the two summands exchanged exchanges the diagonal blocks. -/
theorem blockRead_swap (e : Fin N₁ ⊕ Fin N₂ ≃ Fin N) (g U : ComplexGL N) :
    (blockRead ((Equiv.sumComm _ _).trans e) g U).toBlocks₁₁ = (blockRead e g U).toBlocks₂₂ ∧
    (blockRead ((Equiv.sumComm _ _).trans e) g U).toBlocks₁₂ = (blockRead e g U).toBlocks₂₁ ∧
    (blockRead ((Equiv.sumComm _ _).trans e) g U).toBlocks₂₁ = (blockRead e g U).toBlocks₁₂ := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> simp [toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂,
    blockRead_apply]

/-- The upper-left block of an L-parameter whose conjugate is block diagonal is an L-parameter. -/
theorem exists_firstBlock (φ : LRep k W N) (e : Fin N₁ ⊕ Fin N₂ ≃ Fin N) (g : ComplexGL N)
    (h₁₂ : ∀ x, (blockRead e g (φ.val x)).toBlocks₁₂ = 0)
    (h₂₁ : ∀ x, (blockRead e g (φ.val x)).toBlocks₂₁ = 0) :
    ∃ φ₁ : LRep k W N₁, ∀ x,
      ((φ₁.val x : ComplexGL N₁) : Matrix (Fin N₁) (Fin N₁) ℂ) =
        (blockRead e g (φ.val x)).toBlocks₁₁ := by
  set B : LSource k W → Matrix (Fin N₁ ⊕ Fin N₂) (Fin N₁ ⊕ Fin N₂) ℂ :=
    fun x => blockRead e g (φ.val x) with hB
  have hmul : ∀ x y, (B (x * y)).toBlocks₁₁ = (B x).toBlocks₁₁ * (B y).toBlocks₁₁ := by
    intro x y
    simp only [hB, map_mul, blockRead_mul]
    exact toBlocks₁₁_mul_of_toBlocks₁₂ (h₁₂ x)
  have hone : (B 1).toBlocks₁₁ = 1 := by
    simp only [hB, map_one, blockRead_one]
    ext i j
    simp [toBlocks₁₁, one_apply]
  let f : LHom k W N₁ :=
    { toFun := fun x => ⟨(B x).toBlocks₁₁, (B x⁻¹).toBlocks₁₁,
        by rw [← hmul, mul_inv_cancel, hone], by rw [← hmul, inv_mul_cancel, hone]⟩
      map_one' := Units.ext hone
      map_mul' := fun x y => Units.ext (hmul x y) }
  refine ⟨⟨f, ?_, ?_, ?_⟩, fun x => rfl⟩
  · -- semisimple on the Weil group
    intro w
    obtain ⟨hss, -, -⟩ := φ.2
    set P := ((φ.val (weilIn k W w) : ComplexGL N) : Matrix (Fin N) (Fin N) ℂ)
    set p := minpoly ℂ (toLin' P)
    have hp : Squarefree p := (hss w).minpoly_squarefree
    have h0 : aeval P p = 0 := aeval_minpoly_toLin' P
    have hBlk : B (weilIn k W w) = fromBlocks (B (weilIn k W w)).toBlocks₁₁ 0 0
        (B (weilIn k W w)).toBlocks₂₂ := by
      rw [← h₁₂ (weilIn k W w), ← h₂₁ (weilIn k W w), fromBlocks_toBlocks]
    have hB0 : aeval (B (weilIn k W w)) p = 0 := by
      simp only [hB, blockRead, Units.val_mul]
      rw [aeval_algHom_apply, aeval_units_conj]
      change reindexAlgEquiv ℂ ℂ e.symm (_ * aeval P p * _) = 0
      rw [h0, mul_zero, zero_mul, map_zero]
    rw [hBlk, aeval_fromBlocks_zero] at hB0
    have hA : aeval (B (weilIn k W w)).toBlocks₁₁ p = 0 := by
      have := congrArg toBlocks₁₁ hB0
      rw [toBlocks_fromBlocks₁₁] at this
      rw [this]
      ext i j
      simp [toBlocks₁₁]
    exact isSemisimple_toLin'_of_aeval hp hA
  · -- continuity on the Weil group
    obtain ⟨-, hc, -⟩ := φ.2
    have hlin : Continuous fun M : Matrix (Fin N) (Fin N) ℂ =>
        (reindexAlgEquiv ℂ ℂ e.symm ((g : Matrix (Fin N) (Fin N) ℂ) * M *
          (↑g⁻¹ : Matrix (Fin N) (Fin N) ℂ))).toBlocks₁₁ := by
      refine continuous_pi fun i => continuous_pi fun j => ?_
      simp only [toBlocks₁₁, of_apply, coe_reindexAlgEquiv, reindex_apply, submatrix_apply,
        mul_apply]
      fun_prop
    rw [Units.continuous_iff] at hc ⊢
    refine ⟨?_, ?_⟩
    · have := hlin.comp hc.1
      convert this using 1
      ext w : 1
      simp [lWeil, f, hB, blockRead]
    · have := hlin.comp hc.2
      convert this using 1
      ext w : 1
      simp [lWeil, f, hB, blockRead, map_inv]
  · -- algebraic on the Deligne factor
    obtain ⟨-, -, halg⟩ := φ.2
    intro i j
    choose q hq using halg
    refine ⟨∑ a, ∑ b, MvPolynomial.C ((g : Matrix (Fin N) (Fin N) ℂ) (e (Sum.inl i)) a) *
      q a b * MvPolynomial.C ((↑g⁻¹ : Matrix (Fin N) (Fin N) ℂ) b (e (Sum.inl j))), ?_⟩
    intro d
    change (B (deligneIn k W d)).toBlocks₁₁ i j = _
    simp only [hB, toBlocks₁₁, of_apply, blockRead_apply, Units.val_mul, mul_apply,
      Finset.sum_mul, map_sum, MvPolynomial.eval_mul, MvPolynomial.eval_C, hq]
    rw [Finset.sum_comm]

/-- An L-parameter whose conjugate by `g` is block diagonal in the index set
`Fin N₁ ⊕ Fin N₂` is the block sum of its two diagonal blocks, and these blocks
are L-parameters. -/
theorem IsBlockSum.of_blockDiagonal (φ : LRep k W N) (e : Fin N₁ ⊕ Fin N₂ ≃ Fin N)
    (g : ComplexGL N) (h₁₂ : ∀ x, (blockRead e g (φ.val x)).toBlocks₁₂ = 0)
    (h₂₁ : ∀ x, (blockRead e g (φ.val x)).toBlocks₂₁ = 0) :
    ∃ (φ₁ : LRep k W N₁) (φ₂ : LRep k W N₂), IsBlockSum φ φ₁ φ₂ ∧
      (∀ x, ((φ₁.val x : ComplexGL N₁) : Matrix (Fin N₁) (Fin N₁) ℂ) =
        (blockRead e g (φ.val x)).toBlocks₁₁) ∧
      (∀ x, ((φ₂.val x : ComplexGL N₂) : Matrix (Fin N₂) (Fin N₂) ℂ) =
        (blockRead e g (φ.val x)).toBlocks₂₂) := by
  obtain ⟨φ₁, h₁⟩ := exists_firstBlock φ e g h₁₂ h₂₁
  obtain ⟨φ₂, h₂⟩ := exists_firstBlock φ ((Equiv.sumComm _ _).trans e) g
    (fun x => by rw [(blockRead_swap e g _).2.1, h₂₁])
    (fun x => by rw [(blockRead_swap e g _).2.2, h₁₂])
  refine ⟨φ₁, φ₂, ⟨e, g, fun x => ?_⟩, h₁, fun x => by rw [h₂, (blockRead_swap e g _).1]⟩
  have hBlk : blockRead e g (φ.val x) = fromBlocks (blockRead e g (φ.val x)).toBlocks₁₁ 0 0
      (blockRead e g (φ.val x)).toBlocks₂₂ := by
    rw [← h₁₂ x, ← h₂₁ x, fromBlocks_toBlocks]
  rw [h₁, h₂, (blockRead_swap e g _).1, ← hBlk]
  ext i j
  simp [blockRead_apply]

end Langlands.Endoscopy.Parameter
