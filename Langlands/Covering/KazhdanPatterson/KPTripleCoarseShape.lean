import Langlands.Covering.KazhdanPatterson.KPPairCoarseShape
import Langlands.Covering.KazhdanPatterson.KPTripleProducts

/-! # The three-block shape `(p d, q d, r d)` refined into `p + q + r` blocks of size `d` -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory
open GeneralLinear (BlockShape)
open Geometric (BlockRefinement blockIndex)
open NormalizedTwoCocycle.Extension (inl projection projection_inl)

attribute [local instance] trivialCoefficientAction

universe u

section TripleIndex

variable {s A B C : ℕ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (h : A + B + C = s)

/-- In the three-block shape `(A, B, C)`, coordinate `a` of the first block is `a`. -/
theorem ofTriple_index_zero_val
    (a : Fin ((BlockShape.ofTriple A B C hA hB hC h).size ⟨0, (by norm_num : 0 < 3)⟩)) :
    (((BlockShape.ofTriple A B C hA hB hC h).index ⟨0, (by norm_num : 0 < 3)⟩ a : Fin s) : ℕ) = a := by
  simp only [BlockShape.index, Function.Embedding.coeFn_mk, BlockShape.indexEquiv,
    Equiv.trans_apply, finCongr_apply, Fin.val_cast, finSigmaFinEquiv_apply]
  simp

/-- In the three-block shape `(A, B, C)`, coordinate `a` of the second block is `A + a`. -/
theorem ofTriple_index_one_val
    (a : Fin ((BlockShape.ofTriple A B C hA hB hC h).size ⟨1, (by norm_num : 1 < 3)⟩)) :
    (((BlockShape.ofTriple A B C hA hB hC h).index ⟨1, (by norm_num : 1 < 3)⟩ a : Fin s) : ℕ) = A + a := by
  simp only [BlockShape.index, Function.Embedding.coeFn_mk, BlockShape.indexEquiv,
    Equiv.trans_apply, finCongr_apply, Fin.val_cast, finSigmaFinEquiv_apply]
  simp [BlockShape.ofTriple]

/-- In the three-block shape `(A, B, C)`, coordinate `a` of the third block is `A + B + a`. -/
theorem ofTriple_index_two_val
    (a : Fin ((BlockShape.ofTriple A B C hA hB hC h).size ⟨2, (by norm_num : 2 < 3)⟩)) :
    (((BlockShape.ofTriple A B C hA hB hC h).index ⟨2, (by norm_num : 2 < 3)⟩ a : Fin s) : ℕ) =
      A + B + a := by
  simp only [BlockShape.index, Function.Embedding.coeFn_mk, BlockShape.indexEquiv,
    Equiv.trans_apply, finCongr_apply, Fin.val_cast, finSigmaFinEquiv_apply]
  simp [BlockShape.ofTriple, Fin.sum_univ_two]

/-- A coordinate below `A` lies in the first block of `(A, B, C)`. -/
theorem blockIndex_ofTriple_of_lt (x : Fin s) (hx : (x : ℕ) < A) :
    blockIndex (BlockShape.ofTriple A B C hA hB hC h) x = ⟨0, (by norm_num : 0 < 3)⟩ := by
  have hx' : x = (BlockShape.ofTriple A B C hA hB hC h).index ⟨0, (by norm_num : 0 < 3)⟩ ⟨x, by change (x : ℕ) < A; exact hx⟩ :=
    Fin.ext (by rw [ofTriple_index_zero_val])
  rw [hx', Geometric.blockIndex_index]

/-- A coordinate in `[A, A + B)` lies in the second block of `(A, B, C)`. -/
theorem blockIndex_ofTriple_of_mid (x : Fin s) (hx₁ : A ≤ (x : ℕ)) (hx₂ : (x : ℕ) < A + B) :
    blockIndex (BlockShape.ofTriple A B C hA hB hC h) x = ⟨1, (by norm_num : 1 < 3)⟩ := by
  have hx' : x = (BlockShape.ofTriple A B C hA hB hC h).index ⟨1, (by norm_num : 1 < 3)⟩
      ⟨(x : ℕ) - A, by change (x : ℕ) - A < B; omega⟩ :=
    Fin.ext (by rw [ofTriple_index_one_val]; simp only; omega)
  rw [hx', Geometric.blockIndex_index]

/-- A coordinate at least `A + B` lies in the third block of `(A, B, C)`. -/
theorem blockIndex_ofTriple_of_ge (x : Fin s) (hx : A + B ≤ (x : ℕ)) :
    blockIndex (BlockShape.ofTriple A B C hA hB hC h) x = ⟨2, (by norm_num : 2 < 3)⟩ := by
  have hxs := x.isLt
  have hx' : x = (BlockShape.ofTriple A B C hA hB hC h).index ⟨2, (by norm_num : 2 < 3)⟩
      ⟨(x : ℕ) - (A + B), by change (x : ℕ) - (A + B) < C; omega⟩ :=
    Fin.ext (by rw [ofTriple_index_two_val]; simp only; omega)
  rw [hx', Geometric.blockIndex_index]

end TripleIndex

section Shapes

variable {p q r d : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hd : 0 < d)

/-- The ranks of the three blocks of the triple shape add up to `(p + q + r) d`. -/
theorem kpTriple_rank_sum (p q r d : ℕ) : p * d + q * d + r * d = (p + q + r) * d := by ring

/-- The three-block shape `(p d, q d, r d)` of `GL_{(p + q + r) d}`. -/
abbrev kpTripleCoarseShape : BlockShape ((p + q + r) * d) :=
  BlockShape.ofTriple (p * d) (q * d) (r * d) (Nat.mul_pos hp hd) (Nat.mul_pos hq hd)
    (Nat.mul_pos hr hd) (kpTriple_rank_sum p q r d)

/-- The refinement of the three blocks of `kpTripleCoarseShape` into uniform shapes with `p`, `q`
and `r` blocks of size `d`. -/
def kpTripleCoarseRefinement : BlockRefinement (kpTripleCoarseShape hp hq hr hd) :=
  blockTripleFamily (T := BlockShape) (Nat.mul_pos hp hd) (Nat.mul_pos hq hd) (Nat.mul_pos hr hd)
    (kpTriple_rank_sum p q r d) (BlockShape.uniform p d hd) (BlockShape.uniform q d hd)
    (BlockShape.uniform r d hd)

/-- Each block of the triple refinement has a positive number of blocks. -/
theorem kpTripleCoarseRefinement_length_pos (i : Fin (kpTripleCoarseShape hp hq hr hd).length) :
    0 < (kpTripleCoarseRefinement hp hq hr hd i).length := by
  fin_cases i
  exacts [hp, hq, hr]

/-- All blocks of the triple refinement have size `d`. -/
theorem kpTripleCoarseRefinement_size (i : Fin (kpTripleCoarseShape hp hq hr hd).length)
    (l : Fin (kpTripleCoarseRefinement hp hq hr hd i).length) :
    (kpTripleCoarseRefinement hp hq hr hd i).size l = d := by
  fin_cases i <;> rfl

/-- The flattened triple refinement has `p + q + r` blocks. -/
theorem kpTripleCoarse_flatten_length :
    ((kpTripleCoarseShape hp hq hr hd).flatten (kpTripleCoarseRefinement hp hq hr hd)).length =
      p + q + r := by
  change ∑ i : Fin 3, (kpTripleCoarseRefinement hp hq hr hd i).length = p + q + r
  rw [Fin.sum_univ_three]
  rfl

/-- All blocks of the flattened triple refinement have size `d`. -/
theorem kpTripleCoarse_flatten_size
    (j : Fin ((kpTripleCoarseShape hp hq hr hd).flatten
      (kpTripleCoarseRefinement hp hq hr hd)).length) :
    ((kpTripleCoarseShape hp hq hr hd).flatten (kpTripleCoarseRefinement hp hq hr hd)).size j = d :=
  kpTripleCoarseRefinement_size hp hq hr hd _ _

/-- Flattening the refinement gives the uniform shape with `p + q + r` blocks of size `d`. -/
theorem kpTripleCoarse_flatten_eq :
    (kpTripleCoarseShape hp hq hr hd).flatten (kpTripleCoarseRefinement hp hq hr hd) =
      BlockShape.uniform (p + q + r) d hd :=
  BlockShape.ext_of_size (kpTripleCoarse_flatten_length hp hq hr hd)
    (fun j => kpTripleCoarse_flatten_size hp hq hr hd j)

/-- The flattened index of block `j` of the refinement of the first coarse block is `j`. -/
theorem kpTripleCoarse_flattenIndex_zero
    (j : Fin (kpTripleCoarseRefinement hp hq hr hd ⟨0, (by norm_num : 0 < 3)⟩).length) :
    ((kpTripleCoarseShape hp hq hr hd).flattenBlockEquiv (kpTripleCoarseRefinement hp hq hr hd)
      ⟨⟨0, (by norm_num : 0 < 3)⟩, j⟩ : ℕ) = j := by
  change ((finSigmaFinEquiv (⟨⟨0, (by norm_num : 0 < 3)⟩, j⟩ :
    (i : Fin (kpTripleCoarseShape hp hq hr hd).length) ×
      Fin (kpTripleCoarseRefinement hp hq hr hd i).length)) : ℕ) = j
  rw [finSigmaFinEquiv_apply]
  change (∑ i : Fin 0, (kpTripleCoarseRefinement hp hq hr hd (Fin.castLE (Nat.zero_le _) i)).length) +
    (j : ℕ) = j
  rw [Finset.univ_eq_empty, Finset.sum_empty, zero_add]

/-- The flattened index of block `j` of the refinement of the second coarse block is `p + j`. -/
theorem kpTripleCoarse_flattenIndex_one
    (j : Fin (kpTripleCoarseRefinement hp hq hr hd ⟨1, (by norm_num : 1 < 3)⟩).length) :
    ((kpTripleCoarseShape hp hq hr hd).flattenBlockEquiv (kpTripleCoarseRefinement hp hq hr hd)
      ⟨⟨1, (by norm_num : 1 < 3)⟩, j⟩ : ℕ) = p + j := by
  change ((finSigmaFinEquiv (⟨⟨1, (by norm_num : 1 < 3)⟩, j⟩ :
    (i : Fin (kpTripleCoarseShape hp hq hr hd).length) ×
      Fin (kpTripleCoarseRefinement hp hq hr hd i).length)) : ℕ) = p + j
  rw [finSigmaFinEquiv_apply]
  change (∑ i : Fin 1, (kpTripleCoarseRefinement hp hq hr hd
    (Fin.castLE (by norm_num : 1 ≤ 3) i)).length) + (j : ℕ) = p + j
  rw [Fin.sum_univ_one]
  rfl

/-- The flattened index of block `j` of the refinement of the third coarse block is `p + q + j`. -/
theorem kpTripleCoarse_flattenIndex_two
    (j : Fin (kpTripleCoarseRefinement hp hq hr hd ⟨2, (by norm_num : 2 < 3)⟩).length) :
    ((kpTripleCoarseShape hp hq hr hd).flattenBlockEquiv (kpTripleCoarseRefinement hp hq hr hd)
      ⟨⟨2, (by norm_num : 2 < 3)⟩, j⟩ : ℕ) = p + q + j := by
  change ((finSigmaFinEquiv (⟨⟨2, (by norm_num : 2 < 3)⟩, j⟩ :
    (i : Fin (kpTripleCoarseShape hp hq hr hd).length) ×
      Fin (kpTripleCoarseRefinement hp hq hr hd i).length)) : ℕ) = p + q + j
  rw [finSigmaFinEquiv_apply]
  change (∑ i : Fin 2, (kpTripleCoarseRefinement hp hq hr hd
    (Fin.castLE (by norm_num : 2 ≤ 3) i)).length) + (j : ℕ) = p + q + j
  rw [Fin.sum_univ_two]
  rfl

/-- A block shuffle for the triple shape `(p d, q d, r d)` preserves the order of two uniform
blocks in the same coarse block. -/
theorem IsKPUniformBlockShuffle.triple_lt {e : Equiv.Perm (Fin (p + q + r))}
    (h : IsKPUniformBlockShuffle hd
      (BlockShape.leviRootSubsetEquiv ((p + q + r) * d) (kpTripleCoarseShape hp hq hr hd)) e)
    {i j : Fin (p + q + r)} (hij : i < j)
    (hsame : j.val < p ∨ (p ≤ i.val ∧ j.val < p + q) ∨ p + q ≤ i.val) : e i < e j := by
  apply h hij
  rw [kpRootShape_leviRootSubsetEquiv]
  have hi := uniform_index_zero_val (p := p + q) (q := r) hd i
  have hj := uniform_index_zero_val (p := p + q) (q := r) hd j
  have hlt : i.val < j.val := hij
  have hpd : ∀ x y : ℕ, x < y → x * d < y * d := fun x y hxy => Nat.mul_lt_mul_of_pos_right hxy hd
  have hpd' : ∀ x y : ℕ, x ≤ y → x * d ≤ y * d := fun x y hxy => Nat.mul_le_mul_right d hxy
  rcases hsame with hjp | ⟨hpi, hjq⟩ | hqi
  · rw [blockIndex_ofTriple_of_lt _ _ _ _ _ (by rw [hi]; exact hpd _ _ (by omega)),
      blockIndex_ofTriple_of_lt _ _ _ _ _ (by rw [hj]; exact hpd _ _ hjp)]
  · rw [blockIndex_ofTriple_of_mid _ _ _ _ _ (by rw [hi]; exact hpd' _ _ hpi)
        (by rw [hi, ← add_mul]; exact hpd _ _ (by omega)),
      blockIndex_ofTriple_of_mid _ _ _ _ _ (by rw [hj]; exact hpd' _ _ (by omega))
        (by rw [hj, ← add_mul]; exact hpd _ _ hjq)]
  · rw [blockIndex_ofTriple_of_ge _ _ _ _ _ (by rw [hi, ← add_mul]; exact hpd' _ _ hqi),
      blockIndex_ofTriple_of_ge _ _ _ _ _ (by rw [hj, ← add_mul]; exact hpd' _ _ (by omega))]

end Shapes

section FineFamily

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))

variable {p q r d : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hd : 0 < d)

/-- A family of representations of rank `d` indexed by `Fin (p + q + r)`, read on the blocks of
the flattened refinement of `kpTripleCoarseShape`. -/
def kpTripleFineFamily (lam : Fin (p + q + r) → KPFamilyRep K H c ε D d)
    (j : Fin ((kpTripleCoarseShape hp hq hr hd).flatten
      (kpTripleCoarseRefinement hp hq hr hd)).length) :
    KPFamilyRep K H c ε D
      (((kpTripleCoarseShape hp hq hr hd).flatten (kpTripleCoarseRefinement hp hq hr hd)).size j) :=
  rankCastRep K H c ε D (kpTripleCoarse_flatten_size hp hq hr hd j).symm
    (lam (Fin.cast (kpTripleCoarse_flatten_length hp hq hr hd) j))

/-- The fine family on block `j` is the letter of `lam` at the same index. -/
theorem heq_kpTripleFineFamily (lam : Fin (p + q + r) → KPFamilyRep K H c ε D d)
    (j : Fin ((kpTripleCoarseShape hp hq hr hd).flatten
      (kpTripleCoarseRefinement hp hq hr hd)).length) :
    HEq (kpTripleFineFamily K H c ε D hp hq hr hd lam j)
      (lam (Fin.cast (kpTripleCoarse_flatten_length hp hq hr hd) j)) :=
  heq_rankCastRep K H c ε D _ _

/-- The fine family of `lam` on the flattened triple shape is heterogeneously equal to `lam` on the uniform shape. -/
theorem heq_kpTripleFineFamily_uniform (lam : Fin (p + q + r) → KPFamilyRep K H c ε D d) :
    HEq (kpTripleFineFamily K H c ε D hp hq hr hd lam)
      (fun i : Fin (BlockShape.uniform (p + q + r) d hd).length => lam i) := by
  apply Function.hfunext (congrArg (fun C : BlockShape ((p + q + r) * d) => Fin C.length)
    (kpTripleCoarse_flatten_eq hp hq hr hd))
  intro j j' hjj
  have hv : (j : ℕ) = j' := (Fin.heq_ext_iff (kpTripleCoarse_flatten_length hp hq hr hd)).mp hjj
  refine (heq_kpTripleFineFamily K H c ε D hp hq hr hd lam j).trans (heq_of_eq ?_)
  congr 1
  exact Fin.ext hv

/-- On the first coarse block, the nested fine family is the first `p` letters of `lam`. -/
theorem heq_nested_kpTripleFineFamily_zero (lam : Fin (p + q + r) → KPFamilyRep K H c ε D d) :
    HEq (nestedRankRep (kpTripleCoarseShape hp hq hr hd) (kpTripleCoarseRefinement hp hq hr hd)
        K H c ε D (kpTripleFineFamily K H c ε D hp hq hr hd lam) ⟨0, (by norm_num : 0 < 3)⟩)
      (fun j : Fin (BlockShape.uniform p d hd).length =>
        lam ⟨j, by have := j.isLt; change (j : ℕ) < p at this; omega⟩) := by
  apply Function.hfunext rfl
  intro j j' hjj
  have hv : (j : ℕ) = j' := (Fin.heq_ext_iff rfl).mp hjj
  refine (heq_nestedRankRep K H c ε D _ _ _ _ j).trans
    ((heq_kpTripleFineFamily K H c ε D hp hq hr hd lam _).trans (heq_of_eq ?_))
  congr 1
  apply Fin.ext
  rw [Fin.val_cast, kpTripleCoarse_flattenIndex_zero, hv]

/-- On the second coarse block, the nested fine family is the next `q` letters of `lam`. -/
theorem heq_nested_kpTripleFineFamily_one (lam : Fin (p + q + r) → KPFamilyRep K H c ε D d) :
    HEq (nestedRankRep (kpTripleCoarseShape hp hq hr hd) (kpTripleCoarseRefinement hp hq hr hd)
        K H c ε D (kpTripleFineFamily K H c ε D hp hq hr hd lam) ⟨1, (by norm_num : 1 < 3)⟩)
      (fun j : Fin (BlockShape.uniform q d hd).length =>
        lam ⟨p + j, by have := j.isLt; change (j : ℕ) < q at this; omega⟩) := by
  apply Function.hfunext rfl
  intro j j' hjj
  have hv : (j : ℕ) = j' := (Fin.heq_ext_iff rfl).mp hjj
  refine (heq_nestedRankRep K H c ε D _ _ _ _ j).trans
    ((heq_kpTripleFineFamily K H c ε D hp hq hr hd lam _).trans (heq_of_eq ?_))
  congr 1
  apply Fin.ext
  rw [Fin.val_cast, kpTripleCoarse_flattenIndex_one, hv]

/-- On the third coarse block, the nested fine family is the last `r` letters of `lam`. -/
theorem heq_nested_kpTripleFineFamily_two (lam : Fin (p + q + r) → KPFamilyRep K H c ε D d) :
    HEq (nestedRankRep (kpTripleCoarseShape hp hq hr hd) (kpTripleCoarseRefinement hp hq hr hd)
        K H c ε D (kpTripleFineFamily K H c ε D hp hq hr hd lam) ⟨2, (by norm_num : 2 < 3)⟩)
      (fun j : Fin (BlockShape.uniform r d hd).length =>
        lam ⟨p + q + j, by have := j.isLt; change (j : ℕ) < r at this; omega⟩) := by
  apply Function.hfunext rfl
  intro j j' hjj
  have hv : (j : ℕ) = j' := (Fin.heq_ext_iff rfl).mp hjj
  refine (heq_nestedRankRep K H c ε D _ _ _ _ j).trans
    ((heq_kpTripleFineFamily K H c ε D hp hq hr hd lam _).trans (heq_of_eq ?_))
  congr 1
  apply Fin.ext
  rw [Fin.val_cast, kpTripleCoarse_flattenIndex_two, hv]

end FineFamily

end Langlands.KazhdanPatterson
