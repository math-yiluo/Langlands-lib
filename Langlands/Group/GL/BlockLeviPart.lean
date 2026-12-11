import Langlands.Group.GL.ReverseBlocks
import Langlands.Group.GL.TriangularParabolic

/-!
# Block coordinates of the reversed shape and the Levi part of a parabolic element

For a block shape `B` of `n`, reversing the order of the blocks and reversing the order of the
coordinates `x ↦ x.rev` of `Fin n` are compatible: the block of `x.rev` in the reversed shape
is the reverse of the block of `x` (`coordinateBlock_reverse_rev`).

The Levi part of an element `g` of the standard block upper parabolic is its block diagonal
part (`leviPart_apply`); it is the composite of the Library's Levi projection with the block
diagonal embedding, hence a group homomorphism on the parabolic.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.GeneralLinear.BlockShape

variable {n : ℕ} (B : BlockShape n)

/-- The first coordinate of the `i`-th block, as a natural number. -/
def blockOffset (i : ℕ) : ℕ :=
  ∑ k ∈ Finset.range i, if h : k < B.length then B.size ⟨k, h⟩ else 0

theorem val_index_eq_blockOffset (i : Fin B.length) (a : Fin (B.size i)) :
    (B.index i a : ℕ) = B.blockOffset i + a := by
  change ((finSigmaFinEquiv ⟨i, a⟩ : Fin (∑ j, B.size j)) : ℕ) = _
  rw [finSigmaFinEquiv_apply, blockOffset]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun k => if h : k < B.length then B.size ⟨k, h⟩ else 0) i]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : (k : ℕ) < B.length := lt_trans k.2 i.2
  simp only [hk, ↓reduceDIte]
  rfl

theorem blockOffset_succ {k : ℕ} (hk : k < B.length) :
    B.blockOffset (k + 1) = B.blockOffset k + B.size ⟨k, hk⟩ := by
  rw [blockOffset, Finset.sum_range_succ]
  simp only [hk, ↓reduceDIte]
  rfl

theorem blockOffset_length : B.blockOffset B.length = n := by
  rw [blockOffset,
    ← Fin.sum_univ_eq_sum_range (fun k => if h : k < B.length then B.size ⟨k, h⟩ else 0)]
  simp only [Fin.is_lt, ↓reduceDIte, Fin.eta]
  exact B.sum_eq

/-- The first `k` reversed blocks and the first `length - k` blocks fill the whole rank. -/
theorem blockOffset_reverse_add (k : ℕ) (hk : k ≤ B.length) :
    B.reverse.blockOffset k + B.blockOffset (B.length - k) = n := by
  induction k with
  | zero =>
    rw [Nat.sub_zero, blockOffset_length]
    simp [blockOffset]
  | succ k ih =>
    have hk' : k < B.length := hk
    have h1 := B.reverse.blockOffset_succ (k := k) hk'
    have h2 := B.blockOffset_succ (k := B.length - (k + 1)) (by omega)
    rw [show B.length - (k + 1) + 1 = B.length - k by omega] at h2
    have h3 : B.reverse.size ⟨k, hk'⟩ = B.size ⟨B.length - (k + 1), by omega⟩ := rfl
    have := ih (by omega)
    omega

private theorem coordinateBlock_indexEquiv' (p : B.Index) :
    B.coordinateBlock (B.indexEquiv p) = p.1 :=
  congrArg Sigma.fst (B.indexEquiv.symm_apply_apply p)

/-- Reversing the coordinates reverses the blocks. -/
theorem coordinateBlock_reverse_rev (x : Fin n) :
    B.reverse.coordinateBlock x.rev = (B.coordinateBlock x).rev := by
  obtain ⟨⟨i, a⟩, rfl⟩ := B.indexEquiv.surjective x
  rw [coordinateBlock_indexEquiv']
  have hsz : B.reverse.size i.rev = B.size i := by
    rw [reverse_size, Fin.rev_rev]
  have ha : B.size i - 1 - a < B.reverse.size i.rev := by
    rw [hsz]
    omega
  have he : (B.indexEquiv ⟨i, a⟩).rev = B.reverse.indexEquiv ⟨i.rev, ⟨B.size i - 1 - a, ha⟩⟩ := by
    apply Fin.ext
    rw [Fin.val_rev]
    have h1 := B.val_index_eq_blockOffset i a
    have h2 := B.reverse.val_index_eq_blockOffset i.rev ⟨B.size i - 1 - a, ha⟩
    change (B.indexEquiv ⟨i, a⟩ : ℕ) = _ at h1
    change (B.reverse.indexEquiv ⟨i.rev, ⟨B.size i - 1 - a, ha⟩⟩ : ℕ) = _ at h2
    rw [h1, h2]
    simp only [Fin.val_rev]
    have hrev := B.blockOffset_reverse_add (B.length - (i + 1)) (by omega)
    rw [show B.length - (B.length - (i + 1)) = i + 1 by omega] at hrev
    have hsucc := B.blockOffset_succ (k := i) i.2
    have hai : (a : ℕ) < B.size i := a.2
    simp only [Fin.eta] at hsucc
    omega
  rw [he, coordinateBlock_indexEquiv']

/-- Two coordinates lie in the same block exactly when their reverses lie in the same block of
the reversed shape. -/
theorem coordinateBlock_reverse_rev_eq_iff (x y : Fin n) :
    B.reverse.coordinateBlock x.rev = B.reverse.coordinateBlock y.rev ↔
      B.coordinateBlock x = B.coordinateBlock y := by
  rw [coordinateBlock_reverse_rev, coordinateBlock_reverse_rev]
  exact Fin.rev_inj

variable (R : Type*) [CommRing R]

/-- The block diagonal part of an element of the standard block upper parabolic. -/
def leviPart : B.parabolic R →* Langlands.GeneralLinear n R :=
  (B.leviEmbedding R).comp (B.leviProjection R)

theorem leviPart_mem_leviSubgroup (g : B.parabolic R) : B.leviPart R g ∈ B.leviSubgroup R :=
  ⟨_, rfl⟩

/-- The block diagonal part keeps the entries of the diagonal blocks and erases the others. -/
theorem leviPart_apply (g : B.parabolic R) (x y : Fin n) :
    B.leviPart R g x y =
      if B.coordinateBlock x = B.coordinateBlock y then g.val x y else 0 := by
  obtain ⟨⟨i, a⟩, rfl⟩ := B.indexEquiv.surjective x
  obtain ⟨⟨j, b⟩, rfl⟩ := B.indexEquiv.surjective y
  rw [coordinateBlock_indexEquiv', coordinateBlock_indexEquiv']
  change B.leviEmbedding R (B.leviProjection R g) (B.index i a) (B.index j b) = _
  by_cases hij : i = j
  · subst hij
    simp only [ite_true, leviEmbedding_apply_same, leviProjection_apply]
    rfl
  · simp only [hij, ite_false]
    exact B.leviEmbedding_apply_ne R _ a b hij

end Langlands.GeneralLinear.BlockShape
