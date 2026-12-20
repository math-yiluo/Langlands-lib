import Langlands.Endoscopy.Parameter.TensorBlocks

/-! # Block form of a tensor product of block-diagonal L-parameters

Proof of `TensorBlocksStatement`: the Kronecker product of the two conjugating
matrices conjugates `tensorL φ χ` to the Kronecker product of the two reindexed
block-diagonal matrices, and that Kronecker product is the reindexed block-diagonal
matrix of the tensor blocks, indexed by pairs of blocks.
-/

noncomputable section
namespace Langlands.Endoscopy.Parameter
open LocalKind Langlands.LocalFactor CommonClosure

universe u

namespace TensorBlocks

/-- The entry formula of `tensorMatrix`. -/
lemma tensorMatrix_apply {m n : ℕ} (X : Matrix (Fin m) (Fin m) ℂ)
    (Y : Matrix (Fin n) (Fin n) ℂ) (i j : Fin (m * n)) :
    tensorMatrix X Y i j =
      X (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 *
        Y (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 := rfl

/-- `S_1` is the trivial one-dimensional representation of `SL₂`. -/
lemma arthurEntry_one (a : SL₂) (x y : Fin ((1 : ℕ+) : ℕ)) :
    GlobalGL.arthurEntry 1 a x y = 1 := by
  have hx : x.val = 0 := by have h : x.val < 1 := x.isLt; omega
  have hy : y.val = 0 := by have h : y.val < 1 := y.isLt; omega
  simp [GlobalGL.arthurEntry, hx, hy]

/-- The entry formula of `tensorL`. -/
lemma tensorL_apply {W : Type*} [Group W] [TopologicalSpace W] {m n : ℕ}
    (φ : LRep nonarchimedean W m) (χ : LRep nonarchimedean W n) (t : W × SL₂)
    (i j : Fin (m * n)) :
    ((tensorL φ χ).val t).val i j =
      (φ.val t).val (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 *
        (χ.val t).val (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 := rfl

section Blocks
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : Extension F) {r : ℕ}
  {h : Fin r → ℕ}

/-- An entry of `blockFamily` inside the diagonal block `k` is an entry of that block. -/
lemma blockFamily_apply_eq (τ : ∀ i, LRep nonarchimedean (weilSubgroup F E) (h i))
    (c : Fin r → ℤ) (d : Fin r → ℕ+) (t : weilSubgroup F E × SL₂) (k : Fin r)
    (x y : Fin (h k) × Fin (d k)) :
    blockFamily F E τ c d t ⟨k, x⟩ ⟨k, y⟩ = blockEntry F E (τ k) (c k) (d k) t x y :=
  Matrix.blockDiagonal'_apply_eq _ _ _ _

/-- An entry of `blockFamily` outside the diagonal blocks is zero. -/
lemma blockFamily_apply_ne (τ : ∀ i, LRep nonarchimedean (weilSubgroup F E) (h i))
    (c : Fin r → ℤ) (d : Fin r → ℕ+) (t : weilSubgroup F E × SL₂) {k k' : Fin r}
    (x : Fin (h k) × Fin (d k)) (y : Fin (h k') × Fin (d k')) (hk : k ≠ k') :
    blockFamily F E τ c d t ⟨k, x⟩ ⟨k', y⟩ = 0 :=
  Matrix.blockDiagonal'_apply_ne _ _ _ hk

end Blocks

variable {r₁ r₂ : ℕ} {h₁ : Fin r₁ → ℕ} {h₂ : Fin r₂ → ℕ} {d₂ : Fin r₂ → ℕ+}

/-- A pair of blocks `(i, j)` with coordinates `((u, v), w)` corresponds to the
coordinate `(u, 0)` of the block `i` (Deligne length one) and the coordinate
`(v, w)` of the block `j`. -/
def pairEquiv :
    (Σ q : Fin r₁ × Fin r₂, (Fin (h₁ q.1) × Fin (h₂ q.2)) × Fin (d₂ q.2)) ≃
      (Σ i, Fin (h₁ i) × Fin ((1 : ℕ+) : ℕ)) × (Σ j, Fin (h₂ j) × Fin (d₂ j)) where
  toFun x := (⟨x.1.1, (x.2.1.1, ⟨0, PNat.pos 1⟩)⟩, ⟨x.1.2, (x.2.1.2, x.2.2)⟩)
  invFun y := ⟨(y.1.1, y.2.1), ((y.1.2.1, y.2.2.1), y.2.2.2)⟩
  left_inv := by rintro ⟨⟨i, j⟩, ⟨u, v⟩, w⟩; rfl
  right_inv := by
    rintro ⟨⟨i, u, z⟩, ⟨j, v, w⟩⟩
    obtain rfl : z = ⟨0, PNat.pos 1⟩ :=
      Fin.ext (by have h : z.val < 1 := z.isLt; change z.val = 0; omega)
    rfl

/-- The index equivalence of the tensor blocks: split the Weil coordinate of the
block `k` by `finProdFinEquiv`, pass to the pair `σ k`, then to the two factors by
`pairEquiv`, `e₁` and `e₂`, and finally to `Fin (N₁ * N₂)` by `finProdFinEquiv`. -/
def blockEquiv {N₁ N₂ R : ℕ} (σ : Fin R ≃ Fin r₁ × Fin r₂)
    (e₁ : (Σ i, Fin (h₁ i) × Fin ((1 : ℕ+) : ℕ)) ≃ Fin N₁)
    (e₂ : (Σ j, Fin (h₂ j) × Fin (d₂ j)) ≃ Fin N₂) :
    (Σ k, Fin (h₁ (σ k).1 * h₂ (σ k).2) × Fin (d₂ (σ k).2)) ≃ Fin (N₁ * N₂) :=
  (Equiv.sigmaCongrRight fun k =>
      Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl (Fin (d₂ (σ k).2)))).trans <|
    (Equiv.sigmaCongrLeft
        (β := fun q : Fin r₁ × Fin r₂ => (Fin (h₁ q.1) × Fin (h₂ q.2)) × Fin (d₂ q.2))
        σ).trans <|
      pairEquiv.trans <| (Equiv.prodCongr e₁ e₂).trans finProdFinEquiv

/-- The value of `blockEquiv` on the coordinate `(u, w)` of the block `k`. -/
lemma blockEquiv_apply {N₁ N₂ R : ℕ} (σ : Fin R ≃ Fin r₁ × Fin r₂)
    (e₁ : (Σ i, Fin (h₁ i) × Fin ((1 : ℕ+) : ℕ)) ≃ Fin N₁)
    (e₂ : (Σ j, Fin (h₂ j) × Fin (d₂ j)) ≃ Fin N₂) (k : Fin R)
    (u : Fin (h₁ (σ k).1 * h₂ (σ k).2)) (w : Fin (d₂ (σ k).2)) :
    blockEquiv σ e₁ e₂ ⟨k, (u, w)⟩ =
      finProdFinEquiv (e₁ ⟨(σ k).1, ((finProdFinEquiv.symm u).1, ⟨0, PNat.pos 1⟩)⟩,
        e₂ ⟨(σ k).2, ((finProdFinEquiv.symm u).2, w)⟩) := rfl

end TensorBlocks

open TensorBlocks in
/-- `TensorBlocksStatement` holds, with the conjugating matrix `tensorGL (g₁, g₂)` and
the reindexing `TensorBlocks.blockEquiv σ e₁ e₂`. -/
theorem tensorBlocks : TensorBlocksStatement.{u} := by
  intro p _ F E N₁ N₂ r₁ r₂ φ χ h₁ h₂ τ₁ τ₂ c₁ c₂ d₂ e₁ e₂ g₁ g₂ hφ hχ R σ
  refine ⟨blockEquiv σ e₁ e₂, tensorGL (g₁, g₂), fun t => ?_⟩
  change tensorMatrix (g₁ : Matrix (Fin N₁) (Fin N₁) ℂ) (g₂ : Matrix (Fin N₂) (Fin N₂) ℂ) *
      tensorMatrix (φ.val t).val (χ.val t).val = _ *
      tensorMatrix (g₁ : Matrix (Fin N₁) (Fin N₁) ℂ) (g₂ : Matrix (Fin N₂) (Fin N₂) ℂ)
  rw [← tensorMatrix_mul, hφ t, hχ t, tensorMatrix_mul]
  congr 1
  ext i j
  obtain ⟨⟨k, u, w⟩, rfl⟩ := (blockEquiv σ e₁ e₂).surjective i
  obtain ⟨⟨k', u', w'⟩, rfl⟩ := (blockEquiv σ e₁ e₂).surjective j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rw [tensorMatrix_apply, blockEquiv_apply, blockEquiv_apply]
  simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply]
  by_cases hk : k = k'
  · subst hk
    rw [blockFamily_apply_eq, blockFamily_apply_eq, blockFamily_apply_eq]
    simp only [blockEntry, arthurEntry_one]
    rw [tensorL_apply]
    have hpos : 0 < (artinNorm F E).half t.1 :=
      Real.sqrt_pos.mpr ((artinNorm F E).positive t.1)
    have hne : ((artinNorm F E).half t.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    rw [zpow_add₀ hne]
    ring
  · rw [blockFamily_apply_ne _ _ _ _ _ _ _ _ hk]
    have hσ : σ k ≠ σ k' := σ.injective.ne hk
    by_cases h1 : (σ k).1 = (σ k').1
    · have h2 : (σ k).2 ≠ (σ k').2 := fun h2 => hσ (Prod.ext h1 h2)
      rw [blockFamily_apply_ne _ _ _ _ _ _ _ _ h2, mul_zero]
    · rw [blockFamily_apply_ne _ _ _ _ _ _ _ _ h1, zero_mul]

end Langlands.Endoscopy.Parameter
