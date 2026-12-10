import Langlands.Representation.NormalizedIntertwining.BlockDiagonalRefinement
import Langlands.Representation.NormalizedIntertwining.AdjacentPairStages
import Langlands.Representation.NormalizedIntertwining.SegmentReversalGeometry

/-!
# Arrangements of segment members into runs (items)

An arrangement lists items `(i, lo, hi)`, each a run of members `lo, …, hi` of segment `i`, so
that every member of every segment occurs exactly once. Inside an item the members are listed
in increasing order of exponents: position `r` holds member `hi - r`.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric

universe uF uV

section Arrangement

variable {m : ℕ} (n k : Fin m → ℕ)

/-- The number of members of an item `(i, lo, hi)`. -/
def itemLen (x : Fin m × ℕ × ℕ) : ℕ := x.2.2 + 1 - x.2.1

/-- The member at position `r` of item `g`. -/
def memberMap (A : List (Fin m × ℕ × ℕ)) :
    (Σ g : Fin A.length, Fin (itemLen A[g])) → Fin m × ℕ :=
  fun q => ((A[q.1]).1, (A[q.1]).2.2 - q.2)

/-- `A` is an arrangement of the members of the segments of lengths `k i + 1`. -/
structure IsArrangement (A : List (Fin m × ℕ × ℕ)) : Prop where
  valid : ∀ g : Fin A.length, (A[g]).2.1 ≤ (A[g]).2.2 ∧ (A[g]).2.2 ≤ k (A[g]).1
  injective : Function.Injective (memberMap A)
  surjective : ∀ (i : Fin m) (j : ℕ), j ≤ k i → ∃ q, memberMap A q = (i, j)

variable {k} {A : List (Fin m × ℕ × ℕ)}

theorem itemLen_pos (hA : IsArrangement k A) (g : Fin A.length) : 0 < itemLen A[g] := by
  have := (hA.valid g).1
  unfold itemLen
  omega

theorem memberMap_snd_le (hA : IsArrangement k A) (q : Σ g : Fin A.length, Fin (itemLen A[g])) :
    (memberMap A q).2 ≤ k (memberMap A q).1 := by
  have := (hA.valid q.1).2
  change (A[q.1]).2.2 - q.2 ≤ k (A[q.1]).1
  omega

/-- The positions of an arrangement and the segment positions. -/
def memberEquiv (hA : IsArrangement k A) :
    (Σ g : Fin A.length, Fin (itemLen A[g])) ≃ (Σ i, Fin (k i + 1)) :=
  Equiv.ofBijective
    (fun q => ⟨(memberMap A q).1, ⟨(memberMap A q).2, Nat.lt_succ_of_le (memberMap_snd_le hA q)⟩⟩)
    ⟨fun q q' h => hA.injective (by
        have h1 := congrArg Sigma.fst h
        have h2 := congrArg (fun x => (x.2 : ℕ)) h
        exact Prod.ext h1 (by simpa using h2)),
      fun p => by
        obtain ⟨q, hq⟩ := hA.surjective p.1 p.2 (Nat.le_of_lt_succ p.2.isLt)
        refine ⟨q, ?_⟩
        have h1 : (memberMap A q).1 = p.1 := congrArg Prod.fst hq
        have h2 : (memberMap A q).2 = p.2 := congrArg Prod.snd hq
        rcases p with ⟨i, j⟩
        dsimp only at h1 h2 ⊢
        subst h1
        congr 1
        exact Fin.ext h2⟩

theorem memberEquiv_fst (hA : IsArrangement k A) (q : Σ g : Fin A.length, Fin (itemLen A[g])) :
    (memberEquiv hA q).1 = (A[q.1]).1 := rfl

theorem memberEquiv_snd (hA : IsArrangement k A) (q : Σ g : Fin A.length, Fin (itemLen A[g])) :
    ((memberEquiv hA q).2 : ℕ) = (A[q.1]).2.2 - q.2 := rfl

/-- The coarse shape of an arrangement: one block of size `(hi + 1 - lo) (n i + 1)` per item, in
the rank of the segment shape. -/
abbrev arrShape (hA : IsArrangement k A) : BlockShape (∑ i, (k i + 1) * (n i + 1)) where
  length := A.length
  size g := itemLen A[g] * (n (A[g]).1 + 1)
  positive g := Nat.mul_pos (itemLen_pos hA g) (Nat.succ_pos _)
  sum_eq := by
    calc ∑ g : Fin A.length, itemLen A[g] * (n (A[g]).1 + 1)
        = ∑ q : (Σ g : Fin A.length, Fin (itemLen A[g])), (n (A[q.1]).1 + 1) := by
          rw [Fintype.sum_sigma]
          refine Finset.sum_congr rfl fun g _ => ?_
          change _ = ∑ _y : Fin (itemLen A[g]), (n (A[g]).1 + 1)
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ = ∑ p : (Σ i, Fin (k i + 1)), (n p.1 + 1) :=
          Fintype.sum_equiv (memberEquiv hA) _ _ fun q => rfl
      _ = ∑ i, (k i + 1) * (n i + 1) := by
          rw [Fintype.sum_sigma]
          simp

/-- The members of an item `x` as blocks of size `n i + 1`. -/
abbrev itemShape (x : Fin m × ℕ × ℕ) : BlockShape (itemLen x * (n x.1 + 1)) :=
  BlockShape.uniform (itemLen x) (n x.1 + 1) (Nat.succ_pos _)

/-- Inside each item, its members as blocks of size `n i + 1`. -/
abbrev arrRefinement (hA : IsArrangement k A) : BlockRefinement (arrShape n hA) :=
  fun g => itemShape n A[g]

/-- The positions of the flattened arrangement as segment positions. -/
def arrPosition (hA : IsArrangement k A) :
    Fin ((arrShape n hA).flatten (arrRefinement n hA)).length ≃ (Σ i, Fin (k i + 1)) :=
  ((arrShape n hA).flattenBlockEquiv (arrRefinement n hA)).symm.trans (memberEquiv hA)

theorem flatten_arrShape_length (hA : IsArrangement k A) :
    ((arrShape n hA).flatten (arrRefinement n hA)).length = ∑ i, (k i + 1) := by
  rw [← Fintype.card_fin ((arrShape n hA).flatten (arrRefinement n hA)).length,
    Fintype.card_congr (arrPosition n hA), Fintype.card_sigma]
  simp

/-- Permuting the segment shape so that the member at every position is the member of the
arrangement there gives the flattened arrangement shape. -/
theorem permutedShape_segment_eq_arr (hA : IsArrangement k A)
    (z : Equiv.Perm (Fin (∑ i, (k i + 1))))
    (hz : ∀ q, (segmentPosition k).symm (z⁻¹ (Fin.cast (flatten_arrShape_length n hA) q)) =
      arrPosition n hA q) :
    (arrShape n hA).flatten (arrRefinement n hA) = permutedShape (segmentShape n k) z := by
  refine BlockShape.ext_of_size (flatten_arrShape_length n hA) fun q => ?_
  change _ = n ((segmentPosition k).symm (z⁻¹ (Fin.cast (flatten_arrShape_length n hA) q))).1 + 1
  rw [hz]
  rfl

end Arrangement

section Data

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)
  {m : ℕ} (n k : Fin m → ℕ)
  (π : letI := T.topology; ∀ i, SmoothRep.{0, uF, uV} ℂ (GeneralLinear (n i + 1) F.Carrier))
  {A : List (Fin m × ℕ × ℕ)} (hA : IsArrangement k A)

/-- The members of an item, as blocks. -/
def itemBlocks (x : Fin m × ℕ × ℕ) : Blocks.{uF, uV} T (itemShape n x) :=
  fun _ => π x.1

/-- The members inside each item, as blocks. -/
abbrev arrBlocks (g : Fin A.length) : Blocks.{uF, uV} T (arrRefinement n hA g) :=
  itemBlocks T n π A[g]

/-- The real offsets from the centre of the members of an item in decreasing order of exponents,
the order of a segment. -/
def itemSourceOffsets (x : Fin m × ℕ × ℕ) : Fin (itemShape n x).length → ℝ :=
  fun r => ((x.2.2 - x.2.1 : ℕ) : ℝ) / 2 - (r : ℝ)

/-- The real offsets of the members inside each item, in decreasing order of exponents. -/
abbrev arrSourceOffsets (g : Fin A.length) : Fin (arrRefinement n hA g).length → ℝ :=
  itemSourceOffsets n A[g]

/-- The real offsets of the members inside an item from its centre, in increasing order: the
reversal of `arrSourceOffsets`. -/
abbrev arrOffsets : ∀ g : Fin A.length, Fin (arrRefinement n hA g).length → ℝ :=
  permutedOffsets (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm)
    (arrSourceOffsets n k hA)

/-- The centre of every item as a function of the segment parameters. -/
def arrCentre (t : Fin m → ℂ) (g : Fin A.length) : ℂ :=
  t (A[g]).1 + (((k (A[g]).1 : ℝ) / 2 - (((A[g]).2.1 + (A[g]).2.2 : ℕ) : ℝ) / 2 : ℝ) : ℂ)

theorem flattened_arrBlocks_heq (z : Equiv.Perm (Fin (∑ i, (k i + 1))))
    (hz : ∀ q, (segmentPosition k).symm (z⁻¹ (Fin.cast (flatten_arrShape_length n hA) q)) =
      arrPosition n hA q) :
    HEq (Parabolic.flattenedSmoothFamily F T (arrShape n hA) (arrRefinement n hA)
        (arrBlocks T n k π hA))
      (permutedBlocks z (segmentBlocks T k π)) := by
  refine blocks_heq_of_shape_heq T rfl (heq_of_eq (permutedShape_segment_eq_arr n hA z hz))
    (flatten_arrShape_length n hA) _ _ fun q => ?_
  change HEq (π (A[((arrShape n hA).flattenBlockEquiv (arrRefinement n hA)).symm q |>.1]).1)
    (π ((segmentPosition k).symm (z⁻¹ (Fin.cast (flatten_arrShape_length n hA) q))).1)
  rw [hz]
  rfl

theorem flat_arrParameter_heq (z : Equiv.Perm (Fin (∑ i, (k i + 1))))
    (hz : ∀ q, (segmentPosition k).symm (z⁻¹ (Fin.cast (flatten_arrShape_length n hA) q)) =
      arrPosition n hA q) (t : Fin m → ℂ) :
    HEq (flatParameter (arrShape n hA) (arrRefinement n hA)
        (shiftedInner (arrShape n hA) (arrRefinement n hA) (arrOffsets n k hA) (arrCentre k t)))
      (permutedParameter (B := segmentShape n k) z (segmentParameter k t)) := by
  refine param_heq_of_length (flatten_arrShape_length n hA) _ _ fun q => ?_
  obtain ⟨⟨g, r⟩, rfl⟩ := ((arrShape n hA).flattenBlockEquiv (arrRefinement n hA)).surjective q
  change _ = segmentParameter k t (z⁻¹ (Fin.cast (flatten_arrShape_length n hA) _))
  unfold segmentParameter
  rw [hz]
  have hq : ((arrShape n hA).flattenBlockEquiv (arrRefinement n hA)).symm
      (((arrShape n hA).flattenBlockEquiv (arrRefinement n hA)) ⟨g, r⟩) = ⟨g, r⟩ :=
    Equiv.symm_apply_apply _ _
  have hpos : arrPosition n hA (((arrShape n hA).flattenBlockEquiv (arrRefinement n hA)) ⟨g, r⟩) =
      memberEquiv hA ⟨g, r⟩ := by
    change memberEquiv hA (((arrShape n hA).flattenBlockEquiv (arrRefinement n hA)).symm _) = _
    exact congrArg (memberEquiv hA) hq
  rw [hpos]
  change shiftedInner (arrShape n hA) (arrRefinement n hA) (arrOffsets n k hA) (arrCentre k t)
      (((arrShape n hA).flattenBlockEquiv (arrRefinement n hA)).symm
        (((arrShape n hA).flattenBlockEquiv (arrRefinement n hA)) ⟨g, r⟩)).1
      (((arrShape n hA).flattenBlockEquiv (arrRefinement n hA)).symm
        (((arrShape n hA).flattenBlockEquiv (arrRefinement n hA)) ⟨g, r⟩)).2 = _
  rw [hq]
  have hv := (hA.valid g)
  have hr : (r : ℕ) < itemLen A[g] := r.isLt
  unfold itemLen at hr
  change arrCentre k t g + ((arrSourceOffsets n k hA g (Fin.revPerm⁻¹ r) : ℝ) : ℂ) =
    (((k (A[g]).1 : ℝ) / 2 - (((A[g]).2.2 - r : ℕ) : ℝ) : ℝ) : ℂ) + t (A[g]).1
  have hrev : ((Fin.revPerm⁻¹ r : Fin (arrRefinement n hA g).length) : ℕ) =
      itemLen A[g] - 1 - r := by
    rw [Equiv.Perm.inv_def, Fin.revPerm_symm, Fin.revPerm_apply, Fin.val_rev]
    change itemLen A[g] - (r + 1) = _
    omega
  unfold arrCentre arrSourceOffsets itemSourceOffsets
  rw [hrev]
  unfold itemLen
  rw [Nat.cast_sub (by omega : (r : ℕ) ≤ (A[g]).2.2), Nat.cast_sub hv.1, Nat.cast_add,
    Nat.cast_sub (by omega : (r : ℕ) ≤ (A[g]).2.2 + 1 - (A[g]).2.1 - 1),
    Nat.cast_sub (by omega : 1 ≤ (A[g]).2.2 + 1 - (A[g]).2.1),
    Nat.cast_sub (by omega : (A[g]).2.1 ≤ (A[g]).2.2 + 1)]
  push_cast
  ring

end Data

end Langlands.NormalizedIntertwining

