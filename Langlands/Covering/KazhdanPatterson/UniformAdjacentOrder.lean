import Langlands.Covering.KazhdanPatterson.KPLeviWeylIntersections
import Langlands.Group.GL.AdjacentMergeShape
import Langlands.Representation.Aubert.CutTransitionMaps
import Langlands.Representation.Classification.Segments
import Langlands.Representation.CuspidalSupport.TotalConjugatingCountProof

/-! # Minimal representatives for an adjacent merge of equal blocks -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear Geometric CuspidalSupport

variable {m d : ℕ} (hd : 0 < d)

local notation "B" => BlockShape.uniform m d hd

/-- A permutation conjugating a Levi with equal blocks to another standard Levi gives the
same block shape. -/
theorem uniform_conjugatingShape_eq {F : Type*} [Field F] {C : BlockShape (m * d)}
    {w : Equiv.Perm (Fin (m * d))} (hw : ConjugatesLevi (F := F) B C w) : C = B := by
  refine BlockShape.ext_of_size (TotalConjugatingCount.length_eq hw).symm fun j => ?_
  obtain ⟨i, rfl⟩ := (TotalConjugatingCount.blockMap_bijective hw).2 j
  exact TotalConjugatingCount.size_blockMap hw i

private theorem uniform_blockIndex_blockPermutation (e : Equiv.Perm (Fin m)) (x : Fin (m * d)) :
    blockIndex B ((B).blockPermutation e x) = e.symm (blockIndex B x) := by
  have hB : (B).permute e = B := BlockShape.ext_of_size rfl fun _ => rfl
  have h := blockIndex_blockPermutation B e x
  have he := congrArg (fun C : BlockShape (m * d) => (blockIndex C ((B).blockPermutation e x)).val) hB
  exact Fin.ext (he.symm.trans (congrArg Fin.val h))

private theorem uniform_blockIndex_blockPermutation_symm (e : Equiv.Perm (Fin m)) (x : Fin (m * d)) :
    blockIndex B (((B).blockPermutation e).symm x) = e (blockIndex B x) := by
  have he := uniform_blockIndex_blockPermutation hd e (((B).blockPermutation e).symm x)
  rw [Equiv.apply_symm_apply] at he
  exact (Equiv.symm_apply_eq e).mp he.symm

/-- A minimal permutation normalizing a uniform Levi is the order-preserving reordering of
its blocks. -/
theorem exists_uniform_blockPermutation_of_minimal {F : Type*} [Field F]
    {w : Equiv.Perm (Fin (m * d))} (hw : ConjugatesLevi (F := F) B B w)
    (hmin : IsMinimalRepresentative B B w) : ∃ e : Equiv.Perm (Fin m), w = (B).blockPermutation e := by
  let e : Equiv.Perm (Fin m) :=
    (Equiv.ofBijective (blockMap B B w) (TotalConjugatingCount.blockMap_bijective hw)).symm
  let v := (B).blockPermutation e
  refine ⟨e, ?_⟩
  have hB : (B).permute e = B := BlockShape.ext_of_size rfl fun _ => rfl
  have hv := conjugatesLevi_blockPermutation (F := F) B e
  have hvmin := isMinimalRepresentative_blockPermutation B e
  rw [hB] at hv hvmin
  let x : (C : BlockShape (m * d)) × MinimalConjugatingPermutations (F := F) B C :=
    ⟨B, ⟨⟨w, hmin⟩, hw⟩⟩
  let y : (C : BlockShape (m * d)) × MinimalConjugatingPermutations (F := F) B C :=
    ⟨B, ⟨⟨v, hvmin⟩, hv⟩⟩
  have hxy : x = y := by
    apply TotalConjugatingCount.eq_of_blockValue_eq B
    intro i
    change (blockMap B B w i).val = (blockIndex B (v ((B).index i ⟨0, hd⟩))).val
    rw [show blockIndex B (v ((B).index i ⟨0, hd⟩)) = e.symm (blockIndex B ((B).index i ⟨0, hd⟩))
      from uniform_blockIndex_blockPermutation hd e _, blockIndex_index]
    rfl
  exact congrArg (fun z : (C : BlockShape (m * d)) × MinimalConjugatingPermutations (F := F) B C =>
    z.2.val.val) hxy

variable {k : ℕ} (hk : k + 1 < m)

local notation "C" => BlockShape.adjacentMerge B k hk
local notation "collapse" => BlockShape.adjacentCollapse B k hk

/-- Minimality for the adjacent merge fixes the order of the two inducing blocks in the
merged slot. Here `e` is the word of source labels in target order. -/
theorem uniform_blockPermutation_minimal_adjacentMerge_iff (e : Equiv.Perm (Fin m)) :
    IsMinimalRepresentative B C ((B).blockPermutation e) ↔ e ⟨k, by omega⟩ < e ⟨k + 1, hk⟩ := by
  have hB : (B).permute e = B := BlockShape.ext_of_size rfl fun _ => rfl
  have hmin := isMinimalRepresentative_blockPermutation B e
  rw [hB, isMinimalRepresentative_iff] at hmin
  rw [isMinimalRepresentative_iff]
  let a : Fin m := ⟨k, by omega⟩
  let b : Fin m := ⟨k + 1, hk⟩
  have hcoarse (x : Fin (m * d)) : blockIndex C x = collapse (blockIndex B x) := (B).blockIndex_adjacentMerge k hk x
  have hblock (x : Fin (m * d)) : blockIndex B (((B).blockPermutation e).symm x) = e (blockIndex B x) :=
    uniform_blockIndex_blockPermutation_symm hd e x
  have hlt {x y : Fin (m * d)} (hxy : blockIndex B x < blockIndex B y) : x < y :=
    lt_of_not_ge fun hyx => (not_le_of_gt hxy) (blockIndex_monotone B hyx)
  constructor
  · intro hm
    let x := (B).index a ⟨0, hd⟩
    let y := (B).index b ⟨0, hd⟩
    have hx : blockIndex B x = a := blockIndex_index B a ⟨0, hd⟩
    have hy : blockIndex B y = b := blockIndex_index B b ⟨0, hd⟩
    have hab : a < b := Fin.lt_def.mpr (by simp [a, b])
    have hxy : x < y := hlt (by rw [hx, hy]; exact hab)
    have hmerge : blockIndex C x = blockIndex C y := by
      refine (hcoarse x).trans (?_ : collapse (blockIndex B x) = blockIndex C y)
      refine Eq.trans ?_ (hcoarse y).symm
      rw [hx, hy]
      exact ((B).adjacentCollapse_eq_iff k hk a b).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    have he := blockIndex_monotone B (hm.2 x y hmerge hxy).le
    rw [hblock, hblock, hx, hy] at he
    exact lt_of_le_of_ne he (e.injective.ne hab.ne)
  · intro he
    refine ⟨hmin.1, fun x y hxy hlt' => ?_⟩
    have hc := (hcoarse x).symm.trans (hxy.trans (hcoarse y))
    rcases ((B).adjacentCollapse_eq_iff k hk (blockIndex B x) (blockIndex B y)).mp hc with
      h | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact hmin.2 x y h hlt'
    · apply hlt
      rw [hblock, hblock, show blockIndex B x = a from Fin.ext hx,
        show blockIndex B y = b from Fin.ext hy]
      exact he
    · have h := blockIndex_monotone B hlt'.le
      rw [Fin.le_def, hx, hy] at h
      omega

/-- A surviving minimal representative for the adjacent merge normalizes the uniform
Levi. Its two labels in the merged slot occur in increasing order. -/
theorem uniform_adjacentMerge_surviving_word (F : Type*) [Field F]
    {I J : Finset (Fin (m * d - 1))}
    (hI : kpRootShape (m * d) I = B) (hJ : kpRootShape (m * d) J = C)
    {w : Equiv.Perm (Fin (m * d))}
    (hmin : IsMinimalRepresentative (kpRootShape (m * d) I) (kpRootShape (m * d) J) w)
    (hs : BlocksInto I J w) :
    ∃ e : Equiv.Perm (Fin m), w = (B).blockPermutation e ∧
      conjugateRoots I w = I ∧ e ⟨k, by omega⟩ < e ⟨k + 1, hk⟩ := by
  have hconj : ConjugatesLevi (F := F) (kpRootShape (m * d) I)
      (kpRootShape (m * d) (conjugateRoots I w)) w := by
    unfold ConjugatesLevi
    ext g
    rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
    exact (mem_conjugateRoots_levi_iff hmin hs g).symm
  rw [hI] at hconj
  have hB := uniform_conjugatingShape_eq hd hconj
  have heq : conjugateRoots I w = I :=
    (BlockShape.leviRootSubsetEquiv (m * d)).symm.injective (hB.trans hI.symm)
  have hcut : (kpRootShape (m * d) J).cuts ⊆ (kpRootShape (m * d) I).cuts :=
    kpRootShape_cuts_subset (heq ▸ conjugateRoots_subset hs)
  have hs₀ := (isMinimalRepresentative_iff _ _ _).mp hmin
  have hmin₀ : IsMinimalRepresentative B B w := by
    rw [← hI, isMinimalRepresentative_iff]
    exact ⟨hs₀.1, fun a b hab hlt =>
      hs₀.2 a b (Aubert.blockIndex_eq_of_cuts_subset hcut hab) hlt⟩
  rw [hB] at hconj
  obtain ⟨e, he⟩ := exists_uniform_blockPermutation_of_minimal hd hconj hmin₀
  refine ⟨e, he, heq, (uniform_blockPermutation_minimal_adjacentMerge_iff hd hk e).mp ?_⟩
  simpa only [hI, hJ, he] using hmin

end Langlands.KazhdanPatterson
