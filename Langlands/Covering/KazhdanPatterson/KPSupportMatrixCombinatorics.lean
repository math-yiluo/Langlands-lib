import Langlands.Representation.Classification.ProductLeviMinimalIndex
import Langlands.Representation.CuspidalSupport.BlockMap

/-! # Flow matrices of a refinement under a permutation

Let `C = B.flatten S` be a refinement of a block shape `B` and `u` a permutation of the
coordinates. Every block `k` of `C` lies in a block of `B` (its coarse label) and `u` sends its
first coordinate into a block of `B` (its target label). Given a label `cls k` for every block of
`C`, the flow matrix has `(i, j)` entry the multiset of the labels of the blocks of `C` with coarse
label `i` and target label `j`. This module computes its row and column sums and its partial row
sums. -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear Geometric

section Multisets

variable {X : Type*}

/-- A sum of singletons is the image multiset. -/
theorem sum_singleton_eq_map {ι : Type*} (s : Finset ι) (c : ι → X) :
    ∑ k ∈ s, ({c k} : Multiset X) = s.val.map c := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, ih, Finset.cons_val, Multiset.map_cons, Multiset.singleton_add]

/-- The sum of a function over a sum of singletons. -/
theorem sum_map_sum_singleton {ι Y : Type*} [AddCommMonoid Y] (t : Finset ι) (c : ι → X)
    (f : X → Y) : ((∑ k ∈ t, ({c k} : Multiset X)).map f).sum = ∑ k ∈ t, f (c k) := by
  rw [sum_singleton_eq_map, Multiset.map_map, Finset.sum_eq_multiset_sum]
  rfl

/-- Reindexing a sum of singletons along an equivalence compatible with the labels. -/
theorem sum_filter_singleton_equiv {ι ι' β : Type*} [Fintype ι] [Fintype ι'] (φ : ι ≃ ι')
    (q : ι → β) (q' : ι' → β) (hq : ∀ k, q' (φ k) = q k) (cls : ι → X) (cls' : ι' → X)
    (hc : ∀ k, cls' (φ k) = cls k) (P : β → Prop) [DecidablePred P] :
    ∑ k ∈ Finset.univ.filter (fun k => P (q k)), ({cls k} : Multiset X) =
      ∑ l ∈ Finset.univ.filter (fun l => P (q' l)), {cls' l} := by
  refine Finset.sum_equiv φ (fun k => by simp [hq]) (fun k _ => by rw [hc])

end Multisets

section DownSets

/-- A down-closed set of `Fin s` consists of the coordinates below its cardinality. -/
theorem Fin.mem_iff_lt_card_of_downClosed {s : ℕ} (D : Finset (Fin s))
    (hD : ∀ x y, y ≤ x → x ∈ D → y ∈ D) (x : Fin s) : x ∈ D ↔ (x : ℕ) < D.card := by
  constructor
  · intro hx
    have hsub : Finset.Iic x ⊆ D := fun y hy => hD x y (Finset.mem_Iic.mp hy) hx
    have h := Finset.card_le_card hsub
    rw [Fin.card_Iic] at h
    omega
  · intro hx
    by_contra hxD
    have hsub : D ⊆ Finset.Iio x := by
      intro y hy
      rw [Finset.mem_Iio]
      by_contra hyx
      exact hxD (hD y x (le_of_not_gt hyx) hy)
    have h := Finset.card_le_card hsub
    rw [Fin.card_Iio] at h
    omega

end DownSets

section Flow

variable {r : ℕ} (B : BlockShape r) (S : BlockRefinement B) {X : Type*}

/-- The block of `B` containing a block of the refinement `B.flatten S`. -/
def flattenCoarseLabel (k : Fin (B.flatten S).length) : Fin B.length :=
  ((B.flattenBlockEquiv S).symm k).1

/-- The block of `B` containing the image under `u` of the first coordinate of a block of
`B.flatten S`. -/
def flattenTargetLabel (u : Equiv.Perm (Fin r)) (k : Fin (B.flatten S).length) : Fin B.length :=
  blockIndex B (u ((B.flatten S).index k ⟨0, (B.flatten S).positive k⟩))

/-- The flow matrix: its `(i, j)` entry is the multiset of the labels `cls k` of the blocks `k`
of `B.flatten S` in the block `i` of `B` whose first coordinate `u` sends into the block `j`. -/
def blockFlowMatrix (u : Equiv.Perm (Fin r)) (cls : Fin (B.flatten S).length → X)
    (i j : Fin B.length) : Multiset X :=
  ∑ k ∈ Finset.univ.filter
    (fun k => flattenCoarseLabel B S k = i ∧ flattenTargetLabel B S u k = j), {cls k}

theorem blockIndex_eq_flattenCoarseLabel (a : Fin r) :
    blockIndex B a = flattenCoarseLabel B S (blockIndex (B.flatten S) a) :=
  ProductLeviMinimalIndex.blockIndex_eq_flatten B S a

@[simp]
theorem flattenCoarseLabel_flattenBlockEquiv (q : (i : Fin B.length) × Fin (S i).length) :
    flattenCoarseLabel B S (B.flattenBlockEquiv S q) = q.1 := by
  simp [flattenCoarseLabel]

/-- The target label of a block of one refinement is the coarse label of the block of a second
refinement given by the block map. -/
theorem flattenTargetLabel_eq_blockMap (S' : BlockRefinement B) (u : Equiv.Perm (Fin r))
    (k : Fin (B.flatten S).length) :
    flattenTargetLabel B S u k =
      flattenCoarseLabel B S' (CuspidalSupport.blockMap (B.flatten S) (B.flatten S') u k) :=
  blockIndex_eq_flattenCoarseLabel B S' _

/-- A permutation preserving the blocks of `B` does not change coarse labels. -/
theorem flattenCoarseLabel_blockMap_of_mem_blockWeyl (S' : BlockRefinement B)
    {v : Equiv.Perm (Fin r)} (hv : v ∈ blockWeyl B) (k : Fin (B.flatten S).length) :
    flattenCoarseLabel B S' (CuspidalSupport.blockMap (B.flatten S) (B.flatten S') v k) =
      flattenCoarseLabel B S k := by
  rw [← flattenTargetLabel_eq_blockMap, flattenTargetLabel, hv,
    blockIndex_eq_flattenCoarseLabel B S, blockIndex_index]

/-- The row sums of the flow matrix. -/
theorem sum_blockFlowMatrix_row (u : Equiv.Perm (Fin r)) (cls : Fin (B.flatten S).length → X)
    (i : Fin B.length) :
    ∑ j, blockFlowMatrix B S u cls i j =
      ∑ k ∈ Finset.univ.filter (fun k => flattenCoarseLabel B S k = i), {cls k} := by
  classical
  rw [← Finset.sum_fiberwise (Finset.univ.filter (fun k => flattenCoarseLabel B S k = i))
    (flattenTargetLabel B S u)]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold blockFlowMatrix
  rw [Finset.filter_filter]

/-- The column sums of the flow matrix. -/
theorem sum_blockFlowMatrix_column (u : Equiv.Perm (Fin r))
    (cls : Fin (B.flatten S).length → X) (j : Fin B.length) :
    ∑ i, blockFlowMatrix B S u cls i j =
      ∑ k ∈ Finset.univ.filter (fun k => flattenTargetLabel B S u k = j), {cls k} := by
  classical
  rw [← Finset.sum_fiberwise (Finset.univ.filter (fun k => flattenTargetLabel B S u k = j))
    (flattenCoarseLabel B S)]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold blockFlowMatrix
  rw [Finset.filter_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_comm

/-- The partial row sums of the flow matrix over a set of columns. -/
theorem sum_blockFlowMatrix_row_filter (u : Equiv.Perm (Fin r))
    (cls : Fin (B.flatten S).length → X) (i : Fin B.length) (p : Fin B.length → Prop)
    [DecidablePred p] :
    ∑ j ∈ Finset.univ.filter p, blockFlowMatrix B S u cls i j =
      ∑ k ∈ Finset.univ.filter
        (fun k => flattenCoarseLabel B S k = i ∧ p (flattenTargetLabel B S u k)), {cls k} := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ.filter (fun k => flattenCoarseLabel B S k = i ∧
      p (flattenTargetLabel B S u k)))
    (t := Finset.univ.filter p) (g := flattenTargetLabel B S u)
    (fun k hk => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact hk.2)]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  unfold blockFlowMatrix
  rw [Finset.filter_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h3⟩
    exact ⟨⟨h1, h3 ▸ hj⟩, h3⟩
  · rintro ⟨⟨h1, -⟩, h3⟩
    exact ⟨h1, h3⟩

/-- A sum over the blocks of `B.flatten S` in the block `i` of `B` is a sum over the blocks of
`S i`. -/
theorem sum_filter_flattenCoarseLabel {M : Type*} [AddCommMonoid M] (i : Fin B.length)
    (p : Fin (B.flatten S).length → Prop) [DecidablePred p]
    (g : Fin (B.flatten S).length → M) :
    ∑ k ∈ Finset.univ.filter (fun k => flattenCoarseLabel B S k = i ∧ p k), g k =
      ∑ k' ∈ Finset.univ.filter
        (fun k' : Fin (S i).length => p (B.flattenBlockEquiv S ⟨i, k'⟩)),
        g (B.flattenBlockEquiv S ⟨i, k'⟩) := by
  classical
  rw [Finset.sum_filter, Finset.sum_filter, ← (B.flattenBlockEquiv S).sum_comp,
    Fintype.sum_sigma, Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun k' _ => ?_
    simp
  · intro b _ hb
    refine Finset.sum_eq_zero fun k' _ => ?_
    simp [hb]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- The multiset of labels of the blocks of `B.flatten S` in the block `i` of `B`. -/
theorem sum_filter_flattenCoarseLabel_eq_map (i : Fin B.length)
    (cls : Fin (B.flatten S).length → X) :
    ∑ k ∈ Finset.univ.filter (fun k => flattenCoarseLabel B S k = i), ({cls k} : Multiset X) =
      Multiset.map (fun j => cls (B.flattenBlockEquiv S ⟨i, j⟩)) Finset.univ.val := by
  classical
  have h := sum_filter_flattenCoarseLabel B S i (fun _ => True) (fun k => ({cls k} : Multiset X))
  simp only [and_true] at h
  rw [h, Finset.filter_true_of_mem (fun _ _ => trivial), sum_singleton_eq_map]

/-- If `u` is increasing on the block `i` of `B` and sends every block of `B.flatten S` into a
block of `B`, then the coordinates of the block `i` that `u` sends into blocks of `B` at most `j₀`
are those below the total size of the blocks of `S i` with target label at most `j₀`. -/
theorem blockIndex_apply_index_le_iff (u : Equiv.Perm (Fin r)) (i : Fin B.length)
    (hu : StrictMono (fun a : Fin (B.size i) => u (B.index i a)))
    (hblk : ∀ a b, blockIndex (B.flatten S) a = blockIndex (B.flatten S) b →
      blockIndex B (u a) = blockIndex B (u b))
    (j₀ : Fin B.length) (x : Fin (B.size i)) :
    blockIndex B (u (B.index i x)) ≤ j₀ ↔
      (x : ℕ) < ∑ k ∈ Finset.univ.filter (fun k => flattenCoarseLabel B S k = i ∧
          flattenTargetLabel B S u k ≤ j₀), (B.flatten S).size k := by
  classical
  let f : Fin (B.size i) → Fin B.length := fun x => blockIndex B (u (B.index i x))
  have hf_mono : Monotone f := fun x y hxy => blockIndex_monotone B (hu.monotone hxy)
  have hf_const : ∀ x y, blockIndex (S i) x = blockIndex (S i) y → f x = f y := fun x y h =>
    hblk _ _ ((ProductLeviMinimalIndex.blockIndex_flatten_index_eq_iff B S i x y).mpr h)
  have htarget : ∀ k'' : Fin (S i).length,
      flattenTargetLabel B S u (B.flattenBlockEquiv S ⟨i, k''⟩) =
        f ((S i).index k'' ⟨0, (S i).positive k''⟩) := by
    intro k''
    apply hblk
    rw [blockIndex_index, ProductLeviMinimalIndex.blockIndex_flatten_index, blockIndex_index]
  let D := Finset.univ.filter (fun x : Fin (B.size i) => f x ≤ j₀)
  have hD : ∀ x y, y ≤ x → x ∈ D → y ∈ D := by
    intro x y hyx hx
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact (hf_mono hyx).trans hx
  have hcard : D.card = ∑ k ∈ Finset.univ.filter (fun k => flattenCoarseLabel B S k = i ∧
      flattenTargetLabel B S u k ≤ j₀), (B.flatten S).size k := by
    rw [sum_filter_flattenCoarseLabel B S i (fun k => flattenTargetLabel B S u k ≤ j₀)]
    simp only [htarget, B.flatten_size_flattenBlockEquiv S]
    rw [Finset.card_filter, ← (S i).indexEquiv.sum_comp, Fintype.sum_sigma, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k'' _ => ?_
    have hc : ∀ c : Fin ((S i).size k''),
        f ((S i).index k'' c) = f ((S i).index k'' ⟨0, (S i).positive k''⟩) := fun c =>
      hf_const _ _ (by rw [blockIndex_index, blockIndex_index])
    change ∑ c : Fin ((S i).size k''), (if f ((S i).index k'' c) ≤ j₀ then 1 else 0) = _
    simp only [hc]
    split_ifs <;> simp
  rw [← hcard]
  have h := Fin.mem_iff_lt_card_of_downClosed D hD x
  simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact h

/-- The target label of the first block `(i, k')` of `S i`, under the hypotheses of
`blockIndex_apply_index_le_iff`. -/
theorem flattenTargetLabel_flattenBlockEquiv (u : Equiv.Perm (Fin r)) (i : Fin B.length)
    (hblk : ∀ a b, blockIndex (B.flatten S) a = blockIndex (B.flatten S) b →
      blockIndex B (u a) = blockIndex B (u b))
    (k' : Fin (S i).length) :
    flattenTargetLabel B S u (B.flattenBlockEquiv S ⟨i, k'⟩) =
      blockIndex B (u (B.index i ((S i).index k' ⟨0, (S i).positive k'⟩))) := by
  apply hblk
  rw [blockIndex_index, ProductLeviMinimalIndex.blockIndex_flatten_index, blockIndex_index]

/-- If `u` is increasing on the block `i` of `B` and sends every block of `B.flatten S` into a
block of `B`, then the blocks of `S i` whose target label is at most `j₀` are those starting
before the total size of these blocks. -/
theorem flattenTargetLabel_le_iff (u : Equiv.Perm (Fin r)) (i : Fin B.length)
    (hu : StrictMono (fun a : Fin (B.size i) => u (B.index i a)))
    (hblk : ∀ a b, blockIndex (B.flatten S) a = blockIndex (B.flatten S) b →
      blockIndex B (u a) = blockIndex B (u b))
    (j₀ : Fin B.length) (k' : Fin (S i).length) :
    flattenTargetLabel B S u (B.flattenBlockEquiv S ⟨i, k'⟩) ≤ j₀ ↔
      (((S i).index k' ⟨0, (S i).positive k'⟩ : Fin (B.size i)) : ℕ) <
        ∑ k ∈ Finset.univ.filter (fun k => flattenCoarseLabel B S k = i ∧
          flattenTargetLabel B S u k ≤ j₀), (B.flatten S).size k := by
  rw [flattenTargetLabel_flattenBlockEquiv B S u i hblk]
  exact blockIndex_apply_index_le_iff B S u i hu hblk j₀ _

/-- If every off-diagonal entry of the flow matrix vanishes and `u` sends every block of
`B.flatten S` into a block of `B`, then `u` preserves the blocks of `B`. -/
theorem mem_blockWeyl_of_blockFlowMatrix_diagonal (u : Equiv.Perm (Fin r))
    (cls : Fin (B.flatten S).length → X)
    (hblk : ∀ a b, blockIndex (B.flatten S) a = blockIndex (B.flatten S) b →
      blockIndex B (u a) = blockIndex B (u b))
    (hdiag : ∀ i j, i ≠ j → blockFlowMatrix B S u cls i j = 0) : u ∈ blockWeyl B := by
  classical
  intro a
  by_contra hne
  let k := blockIndex (B.flatten S) a
  have h1 : blockIndex B (u a) = flattenTargetLabel B S u k :=
    hblk _ _ (by rw [blockIndex_index])
  have h2 : blockIndex B a = flattenCoarseLabel B S k := blockIndex_eq_flattenCoarseLabel B S a
  have hmem : cls k ∈ blockFlowMatrix B S u cls (flattenCoarseLabel B S k)
      (flattenTargetLabel B S u k) := by
    unfold blockFlowMatrix
    rw [sum_singleton_eq_map]
    exact Multiset.mem_map.mpr ⟨k, by simp, rfl⟩
  have hz := hdiag (flattenCoarseLabel B S k) (flattenTargetLabel B S u k) (fun h => hne (by
    rw [h1, h2, h]))
  rw [hz] at hmem
  exact Multiset.notMem_zero _ hmem

end Flow

end Langlands.KazhdanPatterson
