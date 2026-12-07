import Langlands.Representation.NormalizedIntertwining.SegmentDiagram
import Langlands.Representation.NormalizedIntertwining.RefinementWeyl

/-!
# Keys for the refined segment lists of MW §I.11

Refine each copy of `π_i` in the segment list of `GenericSegmentDiagramStatement` into the
factors `δ_{i,l}` of a presentation `π_i ≅ δ_{i,1}[v_{i,1}] × ⋯ × δ_{i,q_i}[v_{i,q_i}]`. Every
refined block is named by a key `(i, l, c)`: segment `i`, inner factor `l`, copy `c`. This
module numbers the keys in the orders used in Mœglin–Waldspurger (1989), §I.11, p. 642, and
compares the orders of the lists produced by the permutations of the diagram.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric

variable {m : ℕ}

/-- Keys `(i, l, c)` of the refined segment blocks: segment `i`, inner factor `l < len i`,
copy `c ≤ k i`. -/
abbrev SegmentKey (k len : Fin m → ℕ) := Σ i : Fin m, Σ _ : Fin (len i), Fin (k i + 1)

/-- For the consecutively numbered refined segment `(i, l)`, `k i` is the largest copy
index. The segment contains `k i + 1` copies. -/
def refinedSegmentLength (k len : Fin m → ℕ) (q : Fin (∑ i, len i)) : ℕ :=
  k (finSigmaFinEquiv.symm q).1

/-- The key of a block of the refined segment list `δ_{1,1}, …, δ_{1,1}, δ_{1,2}, …`, in
which the refined segment `(i, l)` lists its copies `c` consecutively. -/
def refinedSegmentKey (k len : Fin m → ℕ) :
    Fin (∑ q, (refinedSegmentLength k len q + 1)) ≃ SegmentKey k len :=
  (segmentPosition (refinedSegmentLength k len)).symm.trans
    ((Equiv.sigmaCongrLeft (β := fun x : Σ i, Fin (len i) => Fin (k x.1 + 1))
      finSigmaFinEquiv.symm).trans
      (Equiv.sigmaAssoc (fun i (_ : Fin (len i)) => Fin (k i + 1))))

/-- A presentation shape with literal sizes `n'_{i,l} + 1`. -/
def literalRefinementShape (n len : Fin m → ℕ) (n' : ∀ i, Fin (len i) → ℕ)
    (hsum : ∀ i, ∑ l, (n' i l + 1) = n i + 1) (i : Fin m) : BlockShape (n i + 1) where
  length := len i
  size l := n' i l + 1
  positive _ := Nat.succ_pos _
  sum_eq := hsum i

/-- `segmentPosition`, with values in the positions of `segmentShape n k`. -/
def segmentShapePosition (n k : Fin m → ℕ) :
    (Σ i, Fin (k i + 1)) ≃ Fin (segmentShape n k).length :=
  segmentPosition k

variable (n k len : Fin m → ℕ) (n' : ∀ i, Fin (len i) → ℕ)
  (hsum : ∀ i, ∑ l, (n' i l + 1) = n i + 1) (w' : Equiv.Perm (Fin (segmentShape n k).length))

/-- The refinement of the permuted segment list `π' = w'⁻¹ π`: the block at `j` is a copy of
`π_i` with `i` the segment of `w' j`. -/
def permutedSegmentRefinement : BlockRefinement (permutedShape (segmentShape n k) w'⁻¹) :=
  fun j => literalRefinementShape n len n' hsum ((segmentShapePosition n k).symm (w' j)).1

/-- The key of the refined block `l` of the coarse block `j` of `π'`: `(i, l, c)` where `w' j`
is copy `c` of segment `i`. -/
def coarseSegmentKey :
    (Σ j, Fin (permutedSegmentRefinement n k len n' hsum w' j).length) ≃ SegmentKey k len :=
  (Equiv.sigmaCongrLeft (β := fun y : Σ i, Fin (k i + 1) => Fin (len y.1))
      (w'.trans (segmentShapePosition n k).symm)).trans
    ((Equiv.sigmaAssoc (fun i (_ : Fin (k i + 1)) => Fin (len i))).trans
      (Equiv.sigmaCongrRight fun i =>
        (Equiv.sigmaEquivProd (Fin (k i + 1)) (Fin (len i))).trans
          ((Equiv.prodComm _ _).trans (Equiv.sigmaEquivProd (Fin (len i)) (Fin (k i + 1))).symm)))

/-- The key of a block of the flattened list `π'`. -/
def flatSegmentKey :
    Fin ((permutedShape (segmentShape n k) w'⁻¹).flatten
      (permutedSegmentRefinement n k len n' hsum w')).length ≃ SegmentKey k len :=
  ((permutedShape (segmentShape n k) w'⁻¹).flattenBlockEquiv
      (permutedSegmentRefinement n k len n' hsum w')).symm.trans
    (coarseSegmentKey n k len n' hsum w')

theorem flatSegmentKey_apply (j : Fin (segmentShape n k).length)
    (l : Fin (permutedSegmentRefinement n k len n' hsum w' j).length) :
    flatSegmentKey n k len n' hsum w'
        ((permutedShape (segmentShape n k) w'⁻¹).flattenBlockEquiv
          (permutedSegmentRefinement n k len n' hsum w') ⟨j, l⟩) =
      ⟨((segmentShapePosition n k).symm (w' j)).1, l,
        ((segmentShapePosition n k).symm (w' j)).2⟩ :=
  (congrArg (coarseSegmentKey n k len n' hsum w') (Equiv.symm_apply_apply _ _)).trans rfl

/-! ### Comparing positions through keys -/

/-- The lexicographic order on triples of natural numbers. -/
def Lex3 (a₁ a₂ a₃ b₁ b₂ b₃ : ℕ) : Prop :=
  a₁ < b₁ ∨ (a₁ = b₁ ∧ (a₂ < b₂ ∨ (a₂ = b₂ ∧ a₃ < b₃)))

theorem finSigmaFinEquiv_symm_lt_iff {L : Fin m → ℕ} (p p' : Fin (∑ i, L i)) :
    p < p' ↔ (finSigmaFinEquiv.symm p).1 < (finSigmaFinEquiv.symm p').1 ∨
      ((finSigmaFinEquiv.symm p).1 = (finSigmaFinEquiv.symm p').1 ∧
        (finSigmaFinEquiv.symm p).2.val < (finSigmaFinEquiv.symm p').2.val) := by
  conv_lhs => rw [← finSigmaFinEquiv.apply_symm_apply p, ← finSigmaFinEquiv.apply_symm_apply p']
  exact BlockShape.finSigmaFinEquiv_lt_iff _ _

theorem finSigmaFinEquiv_symm_eq_iff {L : Fin m → ℕ} (p p' : Fin (∑ i, L i)) :
    p = p' ↔ (finSigmaFinEquiv.symm p).1 = (finSigmaFinEquiv.symm p').1 ∧
      (finSigmaFinEquiv.symm p).2.val = (finSigmaFinEquiv.symm p').2.val := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨h₁, h₂⟩
    apply finSigmaFinEquiv.symm.injective
    exact Sigma.ext h₁ ((Fin.heq_ext_iff (by rw [h₁])).mpr h₂)

theorem segmentShapePosition_symm_lt_iff (p p' : Fin (segmentShape n k).length) :
    p < p' ↔ ((segmentShapePosition n k).symm p).1 < ((segmentShapePosition n k).symm p').1 ∨
      (((segmentShapePosition n k).symm p).1 = ((segmentShapePosition n k).symm p').1 ∧
        ((segmentShapePosition n k).symm p).2.val < ((segmentShapePosition n k).symm p').2.val) :=
  finSigmaFinEquiv_symm_lt_iff (L := fun i => k i + 1) p p'

theorem segmentShapePosition_symm_eq_iff (p p' : Fin (segmentShape n k).length) :
    p = p' ↔ ((segmentShapePosition n k).symm p).1 = ((segmentShapePosition n k).symm p').1 ∧
      ((segmentShapePosition n k).symm p).2.val = ((segmentShapePosition n k).symm p').2.val :=
  finSigmaFinEquiv_symm_eq_iff (L := fun i => k i + 1) p p'

/-- Moving whole blocks: the refined blocks of two outer blocks keep their inner order and
follow the order of the moved outer blocks. -/
theorem refinedPermutation_flatten_lt_iff {N : ℕ} (B : BlockShape N) (S : BlockRefinement B)
    (σ : Equiv.Perm (Fin B.length)) (q q' : Σ i : Fin B.length, Fin (S i).length) :
    refinedPermutation B S σ (B.flattenBlockEquiv S q) <
        refinedPermutation B S σ (B.flattenBlockEquiv S q') ↔
      σ q.1 < σ q'.1 ∨ (σ q.1 = σ q'.1 ∧ q.2.val < q'.2.val) := by
  let e := Equiv.sigmaCongrLeft (β := fun j : Fin B.length => Fin (S j).length) σ.symm
  obtain ⟨⟨i, a⟩, rfl⟩ := e.surjective q
  obtain ⟨⟨j, b⟩, rfl⟩ := e.surjective q'
  change (refinedPermutation B S σ (B.flattenBlockEquiv S ⟨σ⁻¹ i, a⟩)).val <
      (refinedPermutation B S σ (B.flattenBlockEquiv S ⟨σ⁻¹ j, b⟩)).val ↔
    σ (σ⁻¹ i) < σ (σ⁻¹ j) ∨ (σ (σ⁻¹ i) = σ (σ⁻¹ j) ∧ a.val < b.val)
  have hσ (x : Fin B.length) : σ (σ⁻¹ x) = x := σ.apply_symm_apply x
  rw [refinedPermutation_apply_val, refinedPermutation_apply_val, hσ, hσ]
  exact (permutedShape B σ).flattenBlockEquiv_lt_iff (permutedRefinement B S σ) _ _

/-- MW's `w` on the positions of `segmentShape n k`. -/
def segmentShapeReversal : Equiv.Perm (Fin (segmentShape n k).length) :=
  segmentReversal k

theorem segmentShapePosition_symm_reversal (p : Fin (segmentShape n k).length) :
    (segmentShapePosition n k).symm (segmentShapeReversal n k p) =
      ⟨((segmentShapePosition n k).symm p).1, Fin.rev ((segmentShapePosition n k).symm p).2⟩ :=
  (segmentPosition k).symm_apply_apply _

/-- Order of the refined blocks after moving the coarse blocks of `π'` by `σ`: the refined
block `l` of the coarse block `j` comes before the refined block `l'` of `j'` exactly when
`(i, c, l)` precedes `(i', c', l')` lexicographically, where `σ j` is copy `c` of segment `i`
and `σ j'` is copy `c'` of segment `i'`. -/
theorem flatSegment_refinedPermutation_lt_iff (σ : Equiv.Perm (Fin (segmentShape n k).length))
    (q q' : Σ j : Fin (segmentShape n k).length,
      Fin (permutedSegmentRefinement n k len n' hsum w' j).length) :
    refinedPermutation _ (permutedSegmentRefinement n k len n' hsum w') σ
        ((permutedShape (segmentShape n k) w'⁻¹).flattenBlockEquiv
          (permutedSegmentRefinement n k len n' hsum w') q) <
      refinedPermutation _ (permutedSegmentRefinement n k len n' hsum w') σ
        ((permutedShape (segmentShape n k) w'⁻¹).flattenBlockEquiv
          (permutedSegmentRefinement n k len n' hsum w') q') ↔
      Lex3 ((segmentShapePosition n k).symm (σ q.1)).1.val
        ((segmentShapePosition n k).symm (σ q.1)).2.val q.2.val
        ((segmentShapePosition n k).symm (σ q'.1)).1.val
        ((segmentShapePosition n k).symm (σ q'.1)).2.val q'.2.val := by
  have h₁ : refinedPermutation _ (permutedSegmentRefinement n k len n' hsum w') σ
        ((permutedShape (segmentShape n k) w'⁻¹).flattenBlockEquiv
          (permutedSegmentRefinement n k len n' hsum w') q) <
      refinedPermutation _ (permutedSegmentRefinement n k len n' hsum w') σ
        ((permutedShape (segmentShape n k) w'⁻¹).flattenBlockEquiv
          (permutedSegmentRefinement n k len n' hsum w') q') ↔
      σ q.1 < σ q'.1 ∨ (σ q.1 = σ q'.1 ∧ q.2.val < q'.2.val) :=
    refinedPermutation_flatten_lt_iff (permutedShape (segmentShape n k) w'⁻¹)
      (permutedSegmentRefinement n k len n' hsum w') σ q q'
  rw [h₁, segmentShapePosition_symm_lt_iff n k (σ q.1) (σ q'.1),
    segmentShapePosition_symm_eq_iff n k (σ q.1) (σ q'.1), Fin.lt_def, ← Fin.val_inj]
  unfold Lex3
  tauto

/-- The key of a refined block, written through the coarse block and the inner position. -/
theorem flatSegmentKey_flatten (q : Σ j : Fin (segmentShape n k).length,
      Fin (permutedSegmentRefinement n k len n' hsum w' j).length) :
    flatSegmentKey n k len n' hsum w'
        ((permutedShape (segmentShape n k) w'⁻¹).flattenBlockEquiv
          (permutedSegmentRefinement n k len n' hsum w') q) =
      ⟨((segmentShapePosition n k).symm (w' q.1)).1, q.2,
        ((segmentShapePosition n k).symm (w' q.1)).2⟩ :=
  flatSegmentKey_apply n k len n' hsum w' q.1 q.2

theorem flatSegment_exists_flatten
    (a : Fin ((permutedShape (segmentShape n k) w'⁻¹).flatten
      (permutedSegmentRefinement n k len n' hsum w')).length) :
    ∃ q : Σ j : Fin (segmentShape n k).length,
        Fin (permutedSegmentRefinement n k len n' hsum w' j).length,
      (permutedShape (segmentShape n k) w'⁻¹).flattenBlockEquiv
        (permutedSegmentRefinement n k len n' hsum w') q = a :=
  ((permutedShape (segmentShape n k) w'⁻¹).flattenBlockEquiv _).surjective a

/-- Moving the coarse blocks back by `w'` lists the refined blocks in the order `(i, c, l)`. -/
theorem flatSegment_move_lt_iff
    (a a' : Fin ((permutedShape (segmentShape n k) w'⁻¹).flatten
      (permutedSegmentRefinement n k len n' hsum w')).length) :
    refinedPermutation _ (permutedSegmentRefinement n k len n' hsum w') w' a <
        refinedPermutation _ (permutedSegmentRefinement n k len n' hsum w') w' a' ↔
      Lex3 (flatSegmentKey n k len n' hsum w' a).1.val
        (flatSegmentKey n k len n' hsum w' a).2.2.val
        (flatSegmentKey n k len n' hsum w' a).2.1.val
        (flatSegmentKey n k len n' hsum w' a').1.val
        (flatSegmentKey n k len n' hsum w' a').2.2.val
        (flatSegmentKey n k len n' hsum w' a').2.1.val := by
  obtain ⟨q, rfl⟩ := flatSegment_exists_flatten n k len n' hsum w' a
  obtain ⟨q', rfl⟩ := flatSegment_exists_flatten n k len n' hsum w' a'
  rw [flatSegment_refinedPermutation_lt_iff, flatSegmentKey_flatten, flatSegmentKey_flatten]

/-- Moving the coarse blocks by `w w'` lists the refined blocks in the order
`(i, k_i - c, l)`. -/
theorem flatSegment_reverseMove_lt_iff
    (a a' : Fin ((permutedShape (segmentShape n k) w'⁻¹).flatten
      (permutedSegmentRefinement n k len n' hsum w')).length) :
    refinedPermutation _ (permutedSegmentRefinement n k len n' hsum w')
          (segmentShapeReversal n k * w') a <
        refinedPermutation _ (permutedSegmentRefinement n k len n' hsum w')
          (segmentShapeReversal n k * w') a' ↔
      Lex3 (flatSegmentKey n k len n' hsum w' a).1.val
        (Fin.rev (flatSegmentKey n k len n' hsum w' a).2.2).val
        (flatSegmentKey n k len n' hsum w' a).2.1.val
        (flatSegmentKey n k len n' hsum w' a').1.val
        (Fin.rev (flatSegmentKey n k len n' hsum w' a').2.2).val
        (flatSegmentKey n k len n' hsum w' a').2.1.val := by
  obtain ⟨q, rfl⟩ := flatSegment_exists_flatten n k len n' hsum w' a
  obtain ⟨q', rfl⟩ := flatSegment_exists_flatten n k len n' hsum w' a'
  rw [flatSegment_refinedPermutation_lt_iff, flatSegmentKey_flatten, flatSegmentKey_flatten,
    Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, segmentShapePosition_symm_reversal,
    segmentShapePosition_symm_reversal]

/-! ### The refined segment list -/

omit n len n' hsum w' in
theorem segmentPosition_symm_lt_iff (k : Fin m → ℕ) (p p' : Fin (∑ i, (k i + 1))) :
    p < p' ↔ ((segmentPosition k).symm p).1 < ((segmentPosition k).symm p').1 ∨
      (((segmentPosition k).symm p).1 = ((segmentPosition k).symm p').1 ∧
        ((segmentPosition k).symm p).2.val < ((segmentPosition k).symm p').2.val) :=
  finSigmaFinEquiv_symm_lt_iff (L := fun i => k i + 1) p p'

omit n len n' hsum w' in
theorem segmentPosition_symm_segmentReversal (k : Fin m → ℕ) (p : Fin (∑ i, (k i + 1))) :
    (segmentPosition k).symm (segmentReversal k p) =
      ⟨((segmentPosition k).symm p).1, Fin.rev ((segmentPosition k).symm p).2⟩ :=
  (segmentPosition k).symm_apply_apply _

omit n n' hsum w' in
theorem refinedSegmentKey_apply (r : Fin (∑ q, (refinedSegmentLength k len q + 1))) :
    refinedSegmentKey k len r =
      ⟨(finSigmaFinEquiv.symm ((segmentPosition (refinedSegmentLength k len)).symm r).1).1,
        (finSigmaFinEquiv.symm ((segmentPosition (refinedSegmentLength k len)).symm r).1).2,
        ((segmentPosition (refinedSegmentLength k len)).symm r).2⟩ :=
  rfl

omit n n' hsum w' in
/-- The refined segment list is ordered by `(i, l, c)`. -/
theorem refinedSegmentKey_lt_iff (r r' : Fin (∑ q, (refinedSegmentLength k len q + 1))) :
    r < r' ↔ Lex3 (refinedSegmentKey k len r).1.val (refinedSegmentKey k len r).2.1.val
      (refinedSegmentKey k len r).2.2.val (refinedSegmentKey k len r').1.val
      (refinedSegmentKey k len r').2.1.val (refinedSegmentKey k len r').2.2.val := by
  rw [refinedSegmentKey_apply, refinedSegmentKey_apply, segmentPosition_symm_lt_iff,
    finSigmaFinEquiv_symm_lt_iff, finSigmaFinEquiv_symm_eq_iff]
  unfold Lex3
  simp only [Fin.lt_def, Fin.ext_iff]
  tauto

omit n n' hsum w' in
/-- `segmentReversal` of the refined segment list reverses the copies of each refined segment. -/
theorem refinedSegmentKey_segmentReversal (r : Fin (∑ q, (refinedSegmentLength k len q + 1))) :
    refinedSegmentKey k len (segmentReversal (refinedSegmentLength k len) r) =
      ⟨(refinedSegmentKey k len r).1, (refinedSegmentKey k len r).2.1,
        Fin.rev (refinedSegmentKey k len r).2.2⟩ := by
  rw [refinedSegmentKey_apply, segmentPosition_symm_segmentReversal]
  rfl

/-- The flattened list and the refined segment list have the same length. -/
theorem flatSegment_length_eq :
    ((permutedShape (segmentShape n k) w'⁻¹).flatten
      (permutedSegmentRefinement n k len n' hsum w')).length =
      ∑ q, (refinedSegmentLength k len q + 1) := by
  simpa only [Fintype.card_fin] using
    Fintype.card_congr ((flatSegmentKey n k len n' hsum w').trans (refinedSegmentKey k len).symm)

/-- The permutation `y₁` of the flattened list (MW's `v w'`, printed p. 642): it moves every refined
block to its place in the refined segment list. -/
def flatSegmentArrangement :
    Equiv.Perm (Fin ((permutedShape (segmentShape n k) w'⁻¹).flatten
      (permutedSegmentRefinement n k len n' hsum w')).length) :=
  (flatSegmentKey n k len n' hsum w').trans
    ((refinedSegmentKey k len).symm.trans (finCongr (flatSegment_length_eq n k len n' hsum w').symm))

/-- `segmentReversal` of the refined segment list, on the positions of the flattened list: MW's
`μ` (printed p. 642). -/
def flatSegmentReversal :
    Equiv.Perm (Fin ((permutedShape (segmentShape n k) w'⁻¹).flatten
      (permutedSegmentRefinement n k len n' hsum w')).length) :=
  (finCongr (flatSegment_length_eq n k len n' hsum w')).trans
    ((segmentReversal (refinedSegmentLength k len)).trans
      (finCongr (flatSegment_length_eq n k len n' hsum w').symm))

/-- `y₁` lists the refined blocks in the order `(i, l, c)`. -/
theorem flatSegmentArrangement_lt_iff
    (a a' : Fin ((permutedShape (segmentShape n k) w'⁻¹).flatten
      (permutedSegmentRefinement n k len n' hsum w')).length) :
    flatSegmentArrangement n k len n' hsum w' a < flatSegmentArrangement n k len n' hsum w' a' ↔
      Lex3 (flatSegmentKey n k len n' hsum w' a).1.val
        (flatSegmentKey n k len n' hsum w' a).2.1.val
        (flatSegmentKey n k len n' hsum w' a).2.2.val
        (flatSegmentKey n k len n' hsum w' a').1.val
        (flatSegmentKey n k len n' hsum w' a').2.1.val
        (flatSegmentKey n k len n' hsum w' a').2.2.val := by
  have h := refinedSegmentKey_lt_iff k len
    ((refinedSegmentKey k len).symm (flatSegmentKey n k len n' hsum w' a))
    ((refinedSegmentKey k len).symm (flatSegmentKey n k len n' hsum w' a'))
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
  exact h

/-- `w y₁` lists the refined blocks in the order `(i, l, k_i - c)`. -/
theorem flatSegmentReversal_arrangement_lt_iff
    (a a' : Fin ((permutedShape (segmentShape n k) w'⁻¹).flatten
      (permutedSegmentRefinement n k len n' hsum w')).length) :
    (flatSegmentReversal n k len n' hsum w' * flatSegmentArrangement n k len n' hsum w') a <
        (flatSegmentReversal n k len n' hsum w' * flatSegmentArrangement n k len n' hsum w') a' ↔
      Lex3 (flatSegmentKey n k len n' hsum w' a).1.val
        (flatSegmentKey n k len n' hsum w' a).2.1.val
        (Fin.rev (flatSegmentKey n k len n' hsum w' a).2.2).val
        (flatSegmentKey n k len n' hsum w' a').1.val
        (flatSegmentKey n k len n' hsum w' a').2.1.val
        (Fin.rev (flatSegmentKey n k len n' hsum w' a').2.2).val := by
  have h := refinedSegmentKey_lt_iff k len
    (segmentReversal (refinedSegmentLength k len)
      ((refinedSegmentKey k len).symm (flatSegmentKey n k len n' hsum w' a)))
    (segmentReversal (refinedSegmentLength k len)
      ((refinedSegmentKey k len).symm (flatSegmentKey n k len n' hsum w' a')))
  rw [refinedSegmentKey_segmentReversal, refinedSegmentKey_segmentReversal,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
  exact h

/-! ### Inversions between the orders

An inversion between two of the orders `(i, c, l)`, `(i, l, c)`, `(i, l, k_i - c)` and
`(i, k_i - c, l)`, in the directions used below, only exchanges two copies of the same segment
`i`, and the copy listed first in the source order has the smaller index `c`. -/

omit n n' hsum w' in
/-- Inversions from the order `(i, c, l)` to the order `(i, l, c)`. -/
theorem segmentKey_inversion_move_arrangement {κ κ' : SegmentKey k len}
    (h₁ : Lex3 κ.1.val κ.2.2.val κ.2.1.val κ'.1.val κ'.2.2.val κ'.2.1.val) (h₂ : Lex3 κ'.1.val κ'.2.1.val κ'.2.2.val κ.1.val κ.2.1.val κ.2.2.val) :
    κ.1 = κ'.1 ∧ κ.2.2.val < κ'.2.2.val := by
  unfold Lex3 at h₁ h₂
  have hi : κ.1 = κ'.1 := Fin.ext (by omega)
  have hk : k κ.1 = k κ'.1 := congrArg k hi
  have hc := κ.2.2.isLt
  have hc' := κ'.2.2.isLt
  exact ⟨hi, by omega⟩

omit n n' hsum w' in
/-- Inversions from the order `(i, l, c)` to the order `(i, k_i - c, l)`. -/
theorem segmentKey_inversion_arrangement_reverseMove {κ κ' : SegmentKey k len}
    (h₁ : Lex3 κ.1.val κ.2.1.val κ.2.2.val κ'.1.val κ'.2.1.val κ'.2.2.val) (h₂ : Lex3 κ'.1.val (Fin.rev κ'.2.2).val κ'.2.1.val κ.1.val (Fin.rev κ.2.2).val κ.2.1.val) :
    κ.1 = κ'.1 ∧ κ.2.2.val < κ'.2.2.val := by
  unfold Lex3 at h₁ h₂
  have hi : κ.1 = κ'.1 := Fin.ext (by omega)
  have hk : k κ.1 = k κ'.1 := congrArg k hi
  have hc := κ.2.2.isLt
  have hc' := κ'.2.2.isLt
  simp only [Fin.val_rev] at h₁ h₂
  exact ⟨hi, by omega⟩

omit n n' hsum w' in
/-- Inversions from the order `(i, l, c)` to the order `(i, l, k_i - c)`. -/
theorem segmentKey_inversion_arrangement_reversal {κ κ' : SegmentKey k len}
    (h₁ : Lex3 κ.1.val κ.2.1.val κ.2.2.val κ'.1.val κ'.2.1.val κ'.2.2.val) (h₂ : Lex3 κ'.1.val κ'.2.1.val (Fin.rev κ'.2.2).val κ.1.val κ.2.1.val (Fin.rev κ.2.2).val) :
    κ.1 = κ'.1 ∧ κ.2.2.val < κ'.2.2.val := by
  unfold Lex3 at h₁ h₂
  have hi : κ.1 = κ'.1 := Fin.ext (by omega)
  have hk : k κ.1 = k κ'.1 := congrArg k hi
  have hc := κ.2.2.isLt
  have hc' := κ'.2.2.isLt
  simp only [Fin.val_rev] at h₁ h₂
  exact ⟨hi, by omega⟩

omit n n' hsum w' in
/-- Inversions from the order `(i, l, k_i - c)` to the order `(i, k_i - c, l)`. -/
theorem segmentKey_inversion_reversal_reverseMove {κ κ' : SegmentKey k len}
    (h₁ : Lex3 κ.1.val κ.2.1.val (Fin.rev κ.2.2).val κ'.1.val κ'.2.1.val (Fin.rev κ'.2.2).val) (h₂ : Lex3 κ'.1.val (Fin.rev κ'.2.2).val κ'.2.1.val κ.1.val (Fin.rev κ.2.2).val κ.2.1.val) :
    κ.1 = κ'.1 ∧ κ.2.2.val < κ'.2.2.val := by
  unfold Lex3 at h₁ h₂
  have hi : κ.1 = κ'.1 := Fin.ext (by omega)
  have hk : k κ.1 = k κ'.1 := congrArg k hi
  have hc := κ.2.2.isLt
  have hc' := κ'.2.2.isLt
  simp only [Fin.val_rev] at h₁ h₂
  exact ⟨hi, by omega⟩

/-- Inversions of `y₁ μ⁻¹` with `μ` the move by `w'`. -/
theorem flatSegment_inversion_move_arrangement (x x' : Fin ((permutedShape (segmentShape n k) w'⁻¹).flatten
      (permutedSegmentRefinement n k len n' hsum w')).length)
    (h₁ : refinedPermutation _ (permutedSegmentRefinement n k len n' hsum w') w' x < refinedPermutation _ (permutedSegmentRefinement n k len n' hsum w') w' x')
    (h₂ : flatSegmentArrangement n k len n' hsum w' x' < flatSegmentArrangement n k len n' hsum w' x) :
    (flatSegmentKey n k len n' hsum w' x).1 = (flatSegmentKey n k len n' hsum w' x').1 ∧ (flatSegmentKey n k len n' hsum w' x).2.2.val < (flatSegmentKey n k len n' hsum w' x').2.2.val :=
  segmentKey_inversion_move_arrangement k len ((flatSegment_move_lt_iff n k len n' hsum w' x x').mp h₁)
    ((flatSegmentArrangement_lt_iff n k len n' hsum w' x' x).mp h₂)

/-- Inversions of `μ₃ y₁⁻¹` with `μ₃` the move by `w w'`. -/
theorem flatSegment_inversion_arrangement_reverseMove (x x' : Fin ((permutedShape (segmentShape n k) w'⁻¹).flatten
      (permutedSegmentRefinement n k len n' hsum w')).length)
    (h₁ : flatSegmentArrangement n k len n' hsum w' x < flatSegmentArrangement n k len n' hsum w' x')
    (h₂ : refinedPermutation _ (permutedSegmentRefinement n k len n' hsum w')
      (segmentShapeReversal n k * w') x' < refinedPermutation _ (permutedSegmentRefinement n k len n' hsum w')
      (segmentShapeReversal n k * w') x) :
    (flatSegmentKey n k len n' hsum w' x).1 = (flatSegmentKey n k len n' hsum w' x').1 ∧ (flatSegmentKey n k len n' hsum w' x).2.2.val < (flatSegmentKey n k len n' hsum w' x').2.2.val :=
  segmentKey_inversion_arrangement_reverseMove k len ((flatSegmentArrangement_lt_iff n k len n' hsum w' x x').mp h₁)
    ((flatSegment_reverseMove_lt_iff n k len n' hsum w' x' x).mp h₂)

/-- Inversions of the reversal `w` of the refined segment list, placed after `y₁`. -/
theorem flatSegment_inversion_arrangement_reversal (x x' : Fin ((permutedShape (segmentShape n k) w'⁻¹).flatten
      (permutedSegmentRefinement n k len n' hsum w')).length)
    (h₁ : flatSegmentArrangement n k len n' hsum w' x < flatSegmentArrangement n k len n' hsum w' x')
    (h₂ : (flatSegmentReversal n k len n' hsum w' * flatSegmentArrangement n k len n' hsum w') x' < (flatSegmentReversal n k len n' hsum w' * flatSegmentArrangement n k len n' hsum w') x) :
    (flatSegmentKey n k len n' hsum w' x).1 = (flatSegmentKey n k len n' hsum w' x').1 ∧ (flatSegmentKey n k len n' hsum w' x).2.2.val < (flatSegmentKey n k len n' hsum w' x').2.2.val :=
  segmentKey_inversion_arrangement_reversal k len ((flatSegmentArrangement_lt_iff n k len n' hsum w' x x').mp h₁)
    ((flatSegmentReversal_arrangement_lt_iff n k len n' hsum w' x' x).mp h₂)

/-- Inversions of `μ₃ (w y₁)⁻¹`. -/
theorem flatSegment_inversion_reversal_reverseMove (x x' : Fin ((permutedShape (segmentShape n k) w'⁻¹).flatten
      (permutedSegmentRefinement n k len n' hsum w')).length)
    (h₁ : (flatSegmentReversal n k len n' hsum w' * flatSegmentArrangement n k len n' hsum w') x < (flatSegmentReversal n k len n' hsum w' * flatSegmentArrangement n k len n' hsum w') x')
    (h₂ : refinedPermutation _ (permutedSegmentRefinement n k len n' hsum w')
      (segmentShapeReversal n k * w') x' < refinedPermutation _ (permutedSegmentRefinement n k len n' hsum w')
      (segmentShapeReversal n k * w') x) :
    (flatSegmentKey n k len n' hsum w' x).1 = (flatSegmentKey n k len n' hsum w' x').1 ∧ (flatSegmentKey n k len n' hsum w' x).2.2.val < (flatSegmentKey n k len n' hsum w' x').2.2.val :=
  segmentKey_inversion_reversal_reverseMove k len ((flatSegmentReversal_arrangement_lt_iff n k len n' hsum w' x x').mp h₁)
    ((flatSegment_reverseMove_lt_iff n k len n' hsum w' x' x).mp h₂)

omit n n' hsum w' in
/-- Inversions from the order `(i, c, l)` to the order `(i, k_i - c, l)`. -/
theorem segmentKey_inversion_move_reverseMove {κ κ' : SegmentKey k len}
    (h₁ : Lex3 κ.1.val κ.2.2.val κ.2.1.val κ'.1.val κ'.2.2.val κ'.2.1.val)
    (h₂ : Lex3 κ'.1.val (Fin.rev κ'.2.2).val κ'.2.1.val κ.1.val (Fin.rev κ.2.2).val κ.2.1.val) :
    κ.1 = κ'.1 ∧ κ.2.2.val < κ'.2.2.val := by
  unfold Lex3 at h₁ h₂
  have hi : κ.1 = κ'.1 := Fin.ext (by omega)
  have hk : k κ.1 = k κ'.1 := congrArg k hi
  have hc := κ.2.2.isLt
  have hc' := κ'.2.2.isLt
  simp only [Fin.val_rev] at h₁ h₂
  exact ⟨hi, by omega⟩

/-- Inversions of `μ₃ μ⁻¹`, with `μ` the move by `w'` and `μ₃` the move by `w w'`. -/
theorem flatSegment_inversion_move_reverseMove (x x' : Fin ((permutedShape (segmentShape n k) w'⁻¹).flatten
      (permutedSegmentRefinement n k len n' hsum w')).length)
    (h₁ : refinedPermutation _ (permutedSegmentRefinement n k len n' hsum w') w' x < refinedPermutation _ (permutedSegmentRefinement n k len n' hsum w') w' x')
    (h₂ : refinedPermutation _ (permutedSegmentRefinement n k len n' hsum w')
      (segmentShapeReversal n k * w') x' < refinedPermutation _ (permutedSegmentRefinement n k len n' hsum w')
      (segmentShapeReversal n k * w') x) :
    (flatSegmentKey n k len n' hsum w' x).1 = (flatSegmentKey n k len n' hsum w' x').1 ∧ (flatSegmentKey n k len n' hsum w' x).2.2.val < (flatSegmentKey n k len n' hsum w' x').2.2.val :=
  segmentKey_inversion_move_reverseMove k len ((flatSegment_move_lt_iff n k len n' hsum w' x x').mp h₁)
    ((flatSegment_reverseMove_lt_iff n k len n' hsum w' x' x).mp h₂)

end Langlands.NormalizedIntertwining
