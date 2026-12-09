import Langlands.Covering.KazhdanPatterson.KPIntegerCoarseProduct
import Langlands.Covering.KazhdanPatterson.KPSupportMatrixCut
import Langlands.Covering.KazhdanPatterson.KPUniformProfileShuffle

/-! # The two-block shape `(p d, q d)` refined into `p + q` blocks of size `d` -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory
open GeneralLinear (BlockShape)
open Geometric (BlockRefinement blockIndex)
open NormalizedTwoCocycle.Extension (inl projection projection_inl)

attribute [local instance] trivialCoefficientAction

universe u

section Shapes

variable {p q d : ℕ} (hp : 0 < p) (hq : 0 < q) (hd : 0 < d)

/-- The two-block shape `(p d, q d)` of `GL_{(p + q) d}`. -/
abbrev kpPairCoarseShape : BlockShape ((p + q) * d) :=
  BlockShape.ofPair (p * d) (q * d) (Nat.mul_pos hp hd) (Nat.mul_pos hq hd) (by ring)

/-- The refinement of the two blocks of `kpPairCoarseShape` into the uniform shapes with `p` and
with `q` blocks of size `d`. -/
def kpPairCoarseRefinement : BlockRefinement (kpPairCoarseShape hp hq hd) :=
  blockPairFamily (T := BlockShape) (Nat.mul_pos hp hd) (Nat.mul_pos hq hd) (by ring)
    (BlockShape.uniform p d hd) (BlockShape.uniform q d hd)

/-- Each block of the pair refinement has a positive number of blocks. -/
theorem kpPairCoarseRefinement_length_pos (i : Fin (kpPairCoarseShape hp hq hd).length) :
    0 < (kpPairCoarseRefinement hp hq hd i).length := by
  obtain ⟨_ | _ | j, hj⟩ := i
  · exact hp
  · exact hq
  · exact absurd hj (by change ¬ j + 1 + 1 < 2; omega)

/-- All blocks of the pair refinement have size `d`. -/
theorem kpPairCoarseRefinement_size (i : Fin (kpPairCoarseShape hp hq hd).length)
    (l : Fin (kpPairCoarseRefinement hp hq hd i).length) :
    (kpPairCoarseRefinement hp hq hd i).size l = d := by
  obtain ⟨_ | _ | j, hj⟩ := i
  · rfl
  · rfl
  · exact absurd hj (by change ¬ j + 1 + 1 < 2; omega)

/-- The flattened refinement has `p + q` blocks. -/
theorem kpPairCoarse_flatten_length :
    ((kpPairCoarseShape hp hq hd).flatten (kpPairCoarseRefinement hp hq hd)).length = p + q := by
  change ∑ i : Fin 2, (kpPairCoarseRefinement hp hq hd i).length = p + q
  rw [Fin.sum_univ_two]
  rfl

/-- All blocks of the flattened pair refinement have size `d`. -/
theorem kpPairCoarse_flatten_size
    (j : Fin ((kpPairCoarseShape hp hq hd).flatten (kpPairCoarseRefinement hp hq hd)).length) :
    ((kpPairCoarseShape hp hq hd).flatten (kpPairCoarseRefinement hp hq hd)).size j = d :=
  kpPairCoarseRefinement_size hp hq hd _ _

/-- Flattening the refinement gives the uniform shape with `p + q` blocks of size `d`. -/
theorem kpPairCoarse_flatten_eq :
    (kpPairCoarseShape hp hq hd).flatten (kpPairCoarseRefinement hp hq hd) =
      BlockShape.uniform (p + q) d hd :=
  BlockShape.ext_of_size (kpPairCoarse_flatten_length hp hq hd)
    (fun j => kpPairCoarse_flatten_size hp hq hd j)

/-- The flattened index of block `j` of the refinement of the first coarse block is `j`. -/
theorem kpPairCoarse_flattenIndex_zero
    (j : Fin (kpPairCoarseRefinement hp hq hd ⟨0, Nat.zero_lt_two⟩).length) :
    ((kpPairCoarseShape hp hq hd).flattenBlockEquiv (kpPairCoarseRefinement hp hq hd)
      ⟨⟨0, Nat.zero_lt_two⟩, j⟩ : ℕ) = j := by
  change ((finSigmaFinEquiv (⟨⟨0, Nat.zero_lt_two⟩, j⟩ :
    (i : Fin (kpPairCoarseShape hp hq hd).length) ×
      Fin (kpPairCoarseRefinement hp hq hd i).length)) : ℕ) = j
  rw [finSigmaFinEquiv_apply]
  change (∑ i : Fin 0, (kpPairCoarseRefinement hp hq hd (Fin.castLE (Nat.zero_le _) i)).length) +
    (j : ℕ) = j
  rw [Finset.univ_eq_empty, Finset.sum_empty, zero_add]

/-- The flattened index of block `j` of the refinement of the second coarse block is `p + j`. -/
theorem kpPairCoarse_flattenIndex_one
    (j : Fin (kpPairCoarseRefinement hp hq hd ⟨1, Nat.one_lt_two⟩).length) :
    ((kpPairCoarseShape hp hq hd).flattenBlockEquiv (kpPairCoarseRefinement hp hq hd)
      ⟨⟨1, Nat.one_lt_two⟩, j⟩ : ℕ) = p + j := by
  change ((finSigmaFinEquiv (⟨⟨1, Nat.one_lt_two⟩, j⟩ :
    (i : Fin (kpPairCoarseShape hp hq hd).length) ×
      Fin (kpPairCoarseRefinement hp hq hd i).length)) : ℕ) = p + j
  rw [finSigmaFinEquiv_apply]
  change (∑ i : Fin 1, (kpPairCoarseRefinement hp hq hd
    (Fin.castLE (Nat.le_of_lt Nat.one_lt_two) i)).length) + (j : ℕ) = p + j
  rw [Fin.sum_univ_one]
  rfl

/-- In the uniform shape, the first coordinate of block `i` is `i * d`. -/
theorem uniform_index_zero_val (i : Fin (BlockShape.uniform (p + q) d hd).length) :
    (((BlockShape.uniform (p + q) d hd).index i ⟨0, hd⟩ : Fin ((p + q) * d)) : ℕ) = i.val * d := by
  simp only [BlockShape.index, Function.Embedding.coeFn_mk, BlockShape.indexEquiv,
    Equiv.trans_apply, finCongr_apply, Fin.val_cast, finSigmaFinEquiv_apply, add_zero]
  change ∑ _x : Fin i.val, d = _
  simp [mul_comm]

/-- A block shuffle for the pair shape `(p d, q d)` preserves the order of two uniform blocks in
the same coarse block. -/
theorem IsKPUniformBlockShuffle.pair_lt {e : Equiv.Perm (Fin (p + q))}
    (h : IsKPUniformBlockShuffle hd
      (BlockShape.leviRootSubsetEquiv ((p + q) * d) (kpPairCoarseShape hp hq hd)) e)
    {i j : Fin (p + q)} (hij : i < j) (hsame : j.val < p ∨ p ≤ i.val) : e i < e j := by
  apply h hij
  rw [kpRootShape_leviRootSubsetEquiv]
  have hi := uniform_index_zero_val (p := p) (q := q) hd i
  have hj := uniform_index_zero_val (p := p) (q := q) hd j
  have hlt : i.val < j.val := hij
  rcases hsame with hjp | hpi
  · have hi0 : blockIndex (kpPairCoarseShape hp hq hd)
        ((BlockShape.uniform (p + q) d hd).index i ⟨0, hd⟩) = ⟨0, Nat.zero_lt_two⟩ := by
      refine (blockIndex_ofPair_eq_zero_iff (Nat.mul_pos hp hd) (Nat.mul_pos hq hd) _ _).mpr ?_
      rw [hi]
      exact Nat.mul_lt_mul_of_pos_right (by omega) hd
    have hj0 : blockIndex (kpPairCoarseShape hp hq hd)
        ((BlockShape.uniform (p + q) d hd).index j ⟨0, hd⟩) = ⟨0, Nat.zero_lt_two⟩ := by
      refine (blockIndex_ofPair_eq_zero_iff (Nat.mul_pos hp hd) (Nat.mul_pos hq hd) _ _).mpr ?_
      rw [hj]
      exact Nat.mul_lt_mul_of_pos_right hjp hd
    rw [hi0, hj0]
  · have hi1 : blockIndex (kpPairCoarseShape hp hq hd)
        ((BlockShape.uniform (p + q) d hd).index i ⟨0, hd⟩) = ⟨1, Nat.one_lt_two⟩ := by
      refine (blockIndex_ofPair_eq_one_iff (Nat.mul_pos hp hd) (Nat.mul_pos hq hd) _ _).mpr ?_
      rw [hi]
      exact Nat.mul_le_mul_right d hpi
    have hj1 : blockIndex (kpPairCoarseShape hp hq hd)
        ((BlockShape.uniform (p + q) d hd).index j ⟨0, hd⟩) = ⟨1, Nat.one_lt_two⟩ := by
      refine (blockIndex_ofPair_eq_one_iff (Nat.mul_pos hp hd) (Nat.mul_pos hq hd) _ _).mpr ?_
      rw [hj]
      exact Nat.mul_le_mul_right d (by omega)
    rw [hi1, hj1]

end Shapes

section FineFamily

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))

variable {p q d : ℕ} (hp : 0 < p) (hq : 0 < q) (hd : 0 < d)

/-- A family of representations of rank `d` indexed by `Fin (p + q)`, read on the blocks of the
flattened refinement of `kpPairCoarseShape`. -/
def kpPairFineFamily (lam : Fin (p + q) → KPFamilyRep K H c ε D d)
    (j : Fin ((kpPairCoarseShape hp hq hd).flatten (kpPairCoarseRefinement hp hq hd)).length) :
    KPFamilyRep K H c ε D
      (((kpPairCoarseShape hp hq hd).flatten (kpPairCoarseRefinement hp hq hd)).size j) :=
  rankCastRep K H c ε D (kpPairCoarse_flatten_size hp hq hd j).symm
    (lam (Fin.cast (kpPairCoarse_flatten_length hp hq hd) j))

/-- The fine family on block `j` is the letter of `lam` at the same index. -/
theorem heq_kpPairFineFamily (lam : Fin (p + q) → KPFamilyRep K H c ε D d)
    (j : Fin ((kpPairCoarseShape hp hq hd).flatten (kpPairCoarseRefinement hp hq hd)).length) :
    HEq (kpPairFineFamily K H c ε D hp hq hd lam j)
      (lam (Fin.cast (kpPairCoarse_flatten_length hp hq hd) j)) :=
  heq_rankCastRep K H c ε D _ _

/-- On the first coarse block, the nested fine family is the first `p` members of `lam`. -/
theorem heq_nested_kpPairFineFamily_zero (lam : Fin (p + q) → KPFamilyRep K H c ε D d) :
    HEq (nestedRankRep (kpPairCoarseShape hp hq hd) (kpPairCoarseRefinement hp hq hd) K H c ε D
        (kpPairFineFamily K H c ε D hp hq hd lam) ⟨0, Nat.zero_lt_two⟩)
      (fun j : Fin (BlockShape.uniform p d hd).length =>
        lam ⟨j, by have := j.isLt; change (j : ℕ) < p at this; omega⟩) := by
  apply Function.hfunext rfl
  intro j j' hjj
  have hv : (j : ℕ) = j' := (Fin.heq_ext_iff rfl).mp hjj
  refine (heq_nestedRankRep K H c ε D _ _ _ _ j).trans
    ((heq_kpPairFineFamily K H c ε D hp hq hd lam _).trans (heq_of_eq ?_))
  congr 1
  apply Fin.ext
  rw [Fin.val_cast, kpPairCoarse_flattenIndex_zero, hv]

/-- On the second coarse block, the nested fine family is the last `q` members of `lam`. -/
theorem heq_nested_kpPairFineFamily_one (lam : Fin (p + q) → KPFamilyRep K H c ε D d) :
    HEq (nestedRankRep (kpPairCoarseShape hp hq hd) (kpPairCoarseRefinement hp hq hd) K H c ε D
        (kpPairFineFamily K H c ε D hp hq hd lam) ⟨1, Nat.one_lt_two⟩)
      (fun j : Fin (BlockShape.uniform q d hd).length =>
        lam ⟨p + j, by have := j.isLt; change (j : ℕ) < q at this; omega⟩) := by
  apply Function.hfunext rfl
  intro j j' hjj
  have hv : (j : ℕ) = j' := (Fin.heq_ext_iff rfl).mp hjj
  refine (heq_nestedRankRep K H c ε D _ _ _ _ j).trans
    ((heq_kpPairFineFamily K H c ε D hp hq hd lam _).trans (heq_of_eq ?_))
  congr 1
  apply Fin.ext
  rw [Fin.val_cast, kpPairCoarse_flattenIndex_one, hv]

/-- The fine family of `lam` on the flattened pair shape is heterogeneously equal to `lam` on the
uniform shape. -/
theorem heq_kpPairFineFamily_uniform (lam : Fin (p + q) → KPFamilyRep K H c ε D d) :
    HEq (kpPairFineFamily K H c ε D hp hq hd lam)
      (fun i : Fin (BlockShape.uniform (p + q) d hd).length => lam i) := by
  apply Function.hfunext (congrArg (fun C : BlockShape ((p + q) * d) => Fin C.length)
    (kpPairCoarse_flatten_eq hp hq hd))
  intro j j' hjj
  have hv : (j : ℕ) = j' := (Fin.heq_ext_iff (kpPairCoarse_flatten_length hp hq hd)).mp hjj
  refine (heq_kpPairFineFamily K H c ε D hp hq hd lam j).trans (heq_of_eq ?_)
  congr 1
  exact Fin.ext hv

end FineFamily

end Langlands.KazhdanPatterson
