import Langlands.Endoscopy.Parameter.Tensor

/-! # Block-diagonal decompositions of local L-parameters -/

noncomputable section
namespace Langlands.Endoscopy.Parameter
open Matrix LocalKind

section
variable {k : LocalKind} {W : Type*} [Group W] [TopologicalSpace W] {N N₁ N₂ : ℕ}

/-- `φ ≅ φ₁ ⊕ φ₂`: after one change of basis of `ℂ^N`, every value of `φ` is the
block-diagonal matrix with blocks the values of `φ₁` and `φ₂`, for an identification
`Fin N₁ ⊕ Fin N₂ ≃ Fin N` of the index sets. -/
def IsBlockSum (φ : LRep k W N) (φ₁ : LRep k W N₁) (φ₂ : LRep k W N₂) : Prop :=
  ∃ (e : Fin N₁ ⊕ Fin N₂ ≃ Fin N) (g : ComplexGL N), ∀ x,
    ((g * φ.val x * g⁻¹ : ComplexGL N) : Matrix (Fin N) (Fin N) ℂ) =
      reindex e e (fromBlocks (φ₁.val x : Matrix (Fin N₁) (Fin N₁) ℂ) 0 0
        (φ₂.val x : Matrix (Fin N₂) (Fin N₂) ℂ))

theorem tensorL_apply {M : ℕ} (G : LRep k W M) (φ : LRep k W N) (x : LSource k W)
    (i j : Fin (M * N)) :
    ((tensorL G φ).val x).val i j =
      (G.val x).val (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 *
        (φ.val x).val (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 := rfl

/-- Tensoring with a fixed parameter on the left preserves block-diagonal decompositions. -/
theorem IsBlockSum.tensor {M : ℕ} (G : LRep k W M) {φ : LRep k W N} {φ₁ : LRep k W N₁}
    {φ₂ : LRep k W N₂} (h : IsBlockSum φ φ₁ φ₂) :
    IsBlockSum (tensorL G φ) (tensorL G φ₁) (tensorL G φ₂) := by
  obtain ⟨e, g, hg⟩ := h
  let e' : Fin (M * N₁) ⊕ Fin (M * N₂) ≃ Fin (M * N) :=
    (Equiv.sumCongr finProdFinEquiv.symm finProdFinEquiv.symm).trans
      ((Equiv.prodSumDistrib (Fin M) (Fin N₁) (Fin N₂)).symm.trans
        ((Equiv.prodCongr (Equiv.refl _) e).trans finProdFinEquiv))
  refine ⟨e', tensorGL (1, g), fun x => ?_⟩
  have hx : tensorGL (1, g) * (tensorL G φ).val x * (tensorGL (1, g))⁻¹ =
      tensorGL (G.val x, g * φ.val x * g⁻¹) := by
    change tensorGL (1, g) * tensorGL (G.val x, φ.val x) * (tensorGL (1, g))⁻¹ = _
    rw [← map_inv, ← map_mul, ← map_mul]
    simp
  have hφ := hg x
  ext i j
  obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨a', b'⟩, rfl⟩ := finProdFinEquiv.surjective j
  obtain ⟨c, rfl⟩ := e.surjective b
  obtain ⟨c', rfl⟩ := e.surjective b'
  rw [hx, tensorGL_apply]
  simp only [Equiv.symm_apply_apply]
  have hentry := congrFun (congrFun hφ (e c)) (e c')
  simp only [reindex_apply, submatrix_apply, Equiv.symm_apply_apply] at hentry
  rw [hentry]
  cases c <;> cases c' <;>
    simp [e', fromBlocks, tensorL_apply, Equiv.prodSumDistrib, Equiv.sumCongr]

end

end Langlands.Endoscopy.Parameter
