import Langlands.Group.GL.BlockLeviPart
import Langlands.LinearAlgebra.MatrixPatternAlgebra
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! # Matrix algebras for a standard block decomposition -/

set_option autoImplicit false
noncomputable section

namespace Langlands.GeneralLinear.BlockShape

open MatrixPattern

variable {n : ℕ} (B : BlockShape n)

/-- The support relation for the block diagonal algebra. -/
def sameBlock (x y : Fin n) : Prop := B.coordinateBlock x = B.coordinateBlock y

/-- The support relation for the upper triangular part of the block diagonal algebra. -/
def upperBlock (x y : Fin n) : Prop := B.sameBlock x y ∧ x ≤ y

instance : DecidableRel B.sameBlock := fun x y => decEq (B.coordinateBlock x) (B.coordinateBlock y)
instance : DecidableRel B.upperBlock := fun x y => inferInstanceAs (Decidable (B.sameBlock x y ∧ x ≤ y))

theorem sameBlock_refl (x : Fin n) : B.sameBlock x x := rfl

theorem sameBlock_trans ⦃x y z : Fin n⦄ (h : B.sameBlock x y) (k : B.sameBlock y z) :
    B.sameBlock x z := Eq.trans h k

theorem upperBlock_refl (x : Fin n) : B.upperBlock x x := ⟨rfl, le_rfl⟩

theorem upperBlock_trans ⦃x y z : Fin n⦄ (h : B.upperBlock x y) (k : B.upperBlock y z) :
    B.upperBlock x z := ⟨B.sameBlock_trans h.1 k.1, h.2.trans k.2⟩

theorem sameBlock_reverse_rev (x y : Fin n) :
    B.reverse.sameBlock y.rev x.rev ↔ B.sameBlock x y :=
  (B.coordinateBlock_reverse_rev_eq_iff y x).trans eq_comm

theorem upperBlock_reverse_rev (x y : Fin n) :
    B.reverse.upperBlock y.rev x.rev ↔ B.upperBlock x y :=
  and_congr (B.sameBlock_reverse_rev x y) Fin.rev_le_rev

theorem index_le_iff (i : Fin B.length) (a b : Fin (B.size i)) :
    B.index i a ≤ B.index i b ↔ a ≤ b := by
  change (B.index i a).val ≤ (B.index i b).val ↔ a.val ≤ b.val
  rw [B.val_index_eq_blockOffset, B.val_index_eq_blockOffset, Nat.add_le_add_iff_left]

private theorem sameBlock_index_iff (i j : Fin B.length) (a : Fin (B.size i)) (b : Fin (B.size j)) :
    B.sameBlock (B.index i a) (B.index j b) ↔ i = j := by
  change (B.indexEquiv.symm (B.indexEquiv ⟨i,a⟩)).1 =
    (B.indexEquiv.symm (B.indexEquiv ⟨j,b⟩)).1 ↔ _
  simp only [Equiv.symm_apply_apply]

variable (R E : Type*) [CommRing R] [Ring E] [Algebra R E]

/-- Insert the diagonal blocks in consecutive coordinates. -/
def assembleBlocks : (∀ i, Matrix (Fin (B.size i)) (Fin (B.size i)) E) →ₐ[R]
    Matrix (Fin n) (Fin n) E :=
  (Matrix.reindexAlgEquiv R E B.indexEquiv).toAlgHom.comp
    { Matrix.blockDiagonal'RingHom (fun i => Fin (B.size i)) E with
      commutes' := fun r => by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
        exact (Matrix.blockDiagonal'_smul r _).trans
          (congrArg (r • ·) (Matrix.blockDiagonal'RingHom (fun i => Fin (B.size i)) E).map_one) }

theorem assembleBlocks_index (X : ∀ i, Matrix (Fin (B.size i)) (Fin (B.size i)) E)
    (i : Fin B.length) (a b : Fin (B.size i)) :
    B.assembleBlocks R E X (B.index i a) (B.index i b) = X i a b := by
  change Matrix.blockDiagonal' X (B.indexEquiv.symm (B.indexEquiv ⟨i,a⟩))
    (B.indexEquiv.symm (B.indexEquiv ⟨i,b⟩)) = _
  simp only [Equiv.symm_apply_apply, Matrix.blockDiagonal'_apply_eq]

theorem assembleBlocks_zero (X : ∀ i, Matrix (Fin (B.size i)) (Fin (B.size i)) E)
    (x y : Fin n) (h : ¬B.sameBlock x y) : B.assembleBlocks R E X x y = 0 := by
  obtain ⟨⟨i,a⟩, rfl⟩ := B.indexEquiv.surjective x
  obtain ⟨⟨j,b⟩, rfl⟩ := B.indexEquiv.surjective y
  change Matrix.blockDiagonal' X (B.indexEquiv.symm (B.indexEquiv ⟨i,a⟩))
    (B.indexEquiv.symm (B.indexEquiv ⟨j,b⟩)) = 0
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact Matrix.blockDiagonal'_apply_ne X a b (mt (B.sameBlock_index_iff i j a b).mpr h)

/-- The product of matrix algebras on the blocks is the block diagonal algebra. -/
def blockAlgebraEquiv : (∀ i, Matrix (Fin (B.size i)) (Fin (B.size i)) E) ≃ₐ[R]
    subalgebra R E B.sameBlock B.sameBlock_refl B.sameBlock_trans where
  toFun X := ⟨B.assembleBlocks R E X, B.assembleBlocks_zero R E X⟩
  invFun Y i := Y.val.submatrix (B.index i) (B.index i)
  left_inv X := by
    funext i
    exact Matrix.ext (B.assembleBlocks_index R E X i)
  right_inv Y := by
    apply Subtype.ext
    apply Matrix.ext
    intro x y
    obtain ⟨⟨i,a⟩, rfl⟩ := B.indexEquiv.surjective x
    obtain ⟨⟨j,b⟩, rfl⟩ := B.indexEquiv.surjective y
    let X := fun k => Y.val.submatrix (B.index k) (B.index k)
    change B.assembleBlocks R E X (B.index i a) (B.index j b) = Y.val _ _
    by_cases h : i = j
    · subst j
      exact B.assembleBlocks_index R E X i a b
    · have hxy := mt (B.sameBlock_index_iff i j a b).mp h
      exact (B.assembleBlocks_zero R E X _ _ hxy).trans (Y.property _ _ hxy).symm
  map_mul' X Y := Subtype.ext (map_mul (B.assembleBlocks R E) X Y)
  map_add' X Y := Subtype.ext (map_add (B.assembleBlocks R E) X Y)
  commutes' r := Subtype.ext ((B.assembleBlocks R E).commutes r)

/-- Upper triangularity on each block is equivalent to global upper triangularity
inside the block diagonal algebra. -/
def upperBlockAlgebraEquiv :
    (∀ i, subalgebra R E (fun a b : Fin (B.size i) => a ≤ b) (fun _ => le_rfl) (fun _ _ _ => le_trans)) ≃ₐ[R]
      subalgebra R E B.upperBlock B.upperBlock_refl B.upperBlock_trans where
  toFun X := ⟨B.assembleBlocks R E (fun i => (X i).val), by
    intro x y h
    by_cases hxy : B.sameBlock x y
    · obtain ⟨⟨i,a⟩, rfl⟩ := B.indexEquiv.surjective x
      obtain ⟨⟨j,b⟩, rfl⟩ := B.indexEquiv.surjective y
      have he := (B.sameBlock_index_iff i j a b).mp hxy
      subst j
      exact (B.assembleBlocks_index R E _ i a b).trans
        ((X i).property a b (fun hab => h ⟨hxy, (B.index_le_iff i a b).mpr hab⟩))
    · exact B.assembleBlocks_zero R E _ x y hxy⟩
  invFun Y i := ⟨Y.val.submatrix (B.index i) (B.index i), fun a b h =>
    Y.property _ _ fun k => h ((B.index_le_iff i a b).mp k.2)⟩
  left_inv X := by
    funext i
    exact Subtype.ext (Matrix.ext (B.assembleBlocks_index R E (fun j => (X j).val) i))
  right_inv Y := by
    let Y' : subalgebra R E B.sameBlock B.sameBlock_refl B.sameBlock_trans :=
      ⟨Y.val, fun x y h => Y.property x y (fun k => h k.1)⟩
    have h := congrArg Subtype.val ((B.blockAlgebraEquiv R E).apply_symm_apply Y')
    exact Subtype.ext h
  map_mul' X Y := Subtype.ext (map_mul (B.assembleBlocks R E)
    (fun i => (X i).val) (fun i => (Y i).val))
  map_add' X Y := Subtype.ext (map_add (B.assembleBlocks R E)
    (fun i => (X i).val) (fun i => (Y i).val))
  commutes' r := Subtype.ext ((B.assembleBlocks R E).commutes r)

@[simp] theorem blockAlgebraEquiv_symm_apply (X) (i : Fin B.length) (a b : Fin (B.size i)) :
    (B.blockAlgebraEquiv R E).symm X i a b = X.val (B.index i a) (B.index i b) := rfl

@[simp] theorem upperBlockAlgebraEquiv_symm_apply (X) (i : Fin B.length) (a b : Fin (B.size i)) :
    ((B.upperBlockAlgebraEquiv R E).symm X i).val a b = X.val (B.index i a) (B.index i b) := rfl

end Langlands.GeneralLinear.BlockShape
