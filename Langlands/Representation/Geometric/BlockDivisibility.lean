import Langlands.Representation.CuspidalSupport.TotalConjugatingCountProof
import Langlands.Representation.Geometric.WeylUniquenessProof

/-! # Block sizes under a Levi permutation -/

namespace Langlands.Geometric

open GeneralLinear

variable {n : ℕ}

/-- A standard Levi conjugate to a uniform standard Levi has the same shape. -/
theorem eq_shape_of_uniform_conjugatesLevi {F : Type*} [Field F]
    {B C : BlockShape n} {d : ℕ} (hB : ∀ i, B.size i = d) {w : Equiv.Perm (Fin n)}
    (hw : CuspidalSupport.ConjugatesLevi (F := F) B C w) : B = C := by
  have hC (j : Fin C.length) : C.size j = d := by
    obtain ⟨i, rfl⟩ := CuspidalSupport.TotalConjugatingCount.blockMap_surjective hw j
    rw [CuspidalSupport.TotalConjugatingCount.size_blockMap hw, hB]
  exact CuspidalSupport.TotalConjugatingCount.shape_ext
    (CuspidalSupport.TotalConjugatingCount.length_eq hw)
    (fun i => (hB i).trans (hC _).symm)

/-- A block permutation induced by a minimal representative preserves the
order of fine source blocks having the same coarse parent. -/
theorem blockMap_lt_of_same_coarse_block {B C D : BlockShape n} {w : Equiv.Perm (Fin n)}
    (hw : IsMinimalRepresentative B D w)
    (f : Fin C.length ↪ Fin D.length)
    (hf : ∀ a, blockIndex D (w a) = f (blockIndex C a))
    {i j : Fin C.length} (hij : i < j)
    (hsame : blockIndex B (C.index i ⟨0, C.positive i⟩) =
      blockIndex B (C.index j ⟨0, C.positive j⟩)) :
    f i < f j := by
  let a := C.index i ⟨0, C.positive i⟩
  let b := C.index j ⟨0, C.positive j⟩
  have hab : a < b := C.index_lt_index_of_block_lt hij _ _
  obtain ⟨x, hx⟩ := exists_index_of_blockIndex_eq B (a := a) rfl
  obtain ⟨y, hy⟩ := exists_index_of_blockIndex_eq B (a := b) hsame.symm
  have hwab : w a < w b := by
    rw [← hx, ← hy] at hab ⊢
    exact hw.1 _ ((index_strictMono B _).lt_iff_lt.mp hab)
  have hle := blockIndex_monotone D hwab.le
  rw [hf, hf] at hle
  change f (blockIndex C (C.index i _)) ≤ f (blockIndex C (C.index j _)) at hle
  rw [blockIndex_index, blockIndex_index] at hle
  exact hle.lt_of_ne (f.injective.ne hij.ne)

end Langlands.Geometric
