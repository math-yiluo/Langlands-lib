import Langlands.Representation.NormalizedIntertwining.SegmentReversalGeometry
import Langlands.Representation.NormalizedIntertwining.RefinedIntertwiningAtPoint
import Langlands.Representation.NormalizedIntertwining.SegmentDiagram
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Permutations of centered segments

The fine diagram for Speh blocks uses two different permutations. One sorts
the real parts of the fine parameters. The other moves entire segments in
the order prescribed by a permutation of the coarse blocks.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric

variable {m : ℕ}

/-- Refine each coarse segment block into its equal-rank factors. -/
def uniformSegmentRefinement (n k : Fin m → ℕ) :
    BlockRefinement (segmentBlockShape n k) :=
  segmentRefinement n k

theorem flatten_uniformSegmentRefinement (n k : Fin m → ℕ) :
    (segmentBlockShape n k).flatten (uniformSegmentRefinement n k) = segmentShape n k :=
  flatten_segmentRefinement n k

/-- The permutation of the fine factors that moves whole segment blocks. -/
def segmentBlockPermutation (n k : Fin m → ℕ) (σ : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (∑ i, (k i + 1))) :=
  refinedPermutation (segmentBlockShape n k) (uniformSegmentRefinement n k) σ

/-- The lifted permutation sends a factor to the same position in the moved
segment, using the numbering of the reordered segment lengths. -/
theorem val_segmentBlockPermutation_segmentPosition
    (n k : Fin m → ℕ) (σ : Equiv.Perm (Fin m)) (i : Fin m) (c : Fin (k i + 1)) :
    (segmentBlockPermutation n k σ (segmentPosition k ⟨i, c⟩)).val =
      (segmentPosition (fun j => k (σ⁻¹ j))
        (Equiv.sigmaCongrLeft' (β := fun j => Fin (k j + 1)) σ ⟨i, c⟩)).val := by
  let e := Equiv.sigmaCongrLeft' (β := fun j => Fin (k j + 1)) σ
  have h := Equiv.sum_comp σ.symm (fun i => k i + 1)
  change (Fin.cast h (segmentPosition (fun j => k (σ⁻¹ j))
    (e ((segmentPosition k).symm (segmentPosition k ⟨i, c⟩))))).val = _
  rw [Fin.val_cast, Equiv.symm_apply_apply]

/-- The fine permutation preserves the order of factors within each segment. -/
theorem segmentBlockPermutation_strictMono
    (n k : Fin m → ℕ) (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    StrictMono (fun c : Fin (k i + 1) =>
      segmentBlockPermutation n k σ (segmentPosition k ⟨i, c⟩)) := by
  let e := Equiv.sigmaCongrLeft' (β := fun j => Fin (k j + 1)) σ
  have val_eq (c : Fin (k i + 1)) : (e ⟨i, c⟩).2.val = c.val := by
    exact congrArg (fun z : (Σ j, Fin (k j + 1)) => z.2.val) (e.symm_apply_apply ⟨i, c⟩)
  intro c d hcd
  change c.val < d.val at hcd
  change (segmentBlockPermutation n k σ (segmentPosition k ⟨i, c⟩)).val <
    (segmentBlockPermutation n k σ (segmentPosition k ⟨i, d⟩)).val
  rw [val_segmentBlockPermutation_segmentPosition, val_segmentBlockPermutation_segmentPosition]
  change finSigmaFinEquiv (e ⟨i, c⟩) < finSigmaFinEquiv (e ⟨i, d⟩)
  apply (BlockShape.finSigmaFinEquiv_lt_iff _ _).mpr
  exact Or.inr ⟨rfl, by simpa only [val_eq] using hcd⟩

/-- The inversions of a lifted segment permutation are exactly the pairs of
positions lying over an inversion of the coarse permutation. -/
theorem mem_segmentBlockPermutation_inversions_iff
    (n k : Fin m → ℕ) (σ : Equiv.Perm (Fin m))
    (i j : Fin m) (c : Fin (k i + 1)) (d : Fin (k j + 1)) :
    (segmentPosition k ⟨i, c⟩, segmentPosition k ⟨j, d⟩) ∈
        permutationInversions _ (segmentBlockPermutation n k σ) ↔
      (i, j) ∈ permutationInversions m σ := by
  rw [mem_permutationInversions_iff, mem_permutationInversions_iff]
  change (finSigmaFinEquiv (n := fun l => k l + 1) ⟨i, c⟩ <
    finSigmaFinEquiv (n := fun l => k l + 1) ⟨j, d⟩ ∧ _) ↔ i < j ∧ σ j < σ i
  rw [BlockShape.finSigmaFinEquiv_lt_iff]
  let e := Equiv.sigmaCongrLeft' (β := fun j => Fin (k j + 1)) σ
  have htarget :
      segmentBlockPermutation n k σ (segmentPosition k ⟨j, d⟩) <
        segmentBlockPermutation n k σ (segmentPosition k ⟨i, c⟩) ↔
      σ j < σ i ∨ (σ j = σ i ∧ (e ⟨j, d⟩).2.val < (e ⟨i, c⟩).2.val) := by
    change (segmentBlockPermutation n k σ (segmentPosition k ⟨j, d⟩)).val <
      (segmentBlockPermutation n k σ (segmentPosition k ⟨i, c⟩)).val ↔ _
    rw [val_segmentBlockPermutation_segmentPosition, val_segmentBlockPermutation_segmentPosition]
    exact BlockShape.finSigmaFinEquiv_lt_iff (e ⟨j, d⟩) (e ⟨i, c⟩)
  constructor
  · intro ⟨hsource, ht⟩
    rcases hsource with hij | ⟨hij, hcd⟩
    · refine ⟨hij, (htarget.mp ht).resolve_right ?_⟩
      exact fun he => hij.ne (σ.injective he.1).symm
    · change i = j at hij
      subst j
      exact False.elim (lt_asymm ht (segmentBlockPermutation_strictMono n k σ i hcd))
  · intro ⟨hij, hσ⟩
    exact ⟨Or.inl hij, htarget.mpr (Or.inl hσ)⟩

private def segmentPairPosition (k : Fin m → ℕ) :
    (Σ ij : Fin m × Fin m, Fin (k ij.1 + 1) × Fin (k ij.2 + 1)) ≃
      Fin (∑ i, (k i + 1)) × Fin (∑ i, (k i + 1)) where
  toFun x := (segmentPosition k ⟨x.1.1, x.2.1⟩, segmentPosition k ⟨x.1.2, x.2.2⟩)
  invFun ij :=
    let a := (segmentPosition k).symm ij.1
    let b := (segmentPosition k).symm ij.2
    ⟨(a.1, b.1), (a.2, b.2)⟩
  left_inv := by
    rintro ⟨⟨i, j⟩, ⟨c, d⟩⟩
    exact congrArg₂ (fun (a b : Σ i, Fin (k i + 1)) =>
      (⟨(a.1, b.1), (a.2, b.2)⟩ : Σ ij : Fin m × Fin m, Fin (k ij.1 + 1) × Fin (k ij.2 + 1)))
      ((segmentPosition k).symm_apply_apply ⟨i, c⟩) ((segmentPosition k).symm_apply_apply ⟨j, d⟩)
  right_inv := by
    rintro ⟨i, j⟩
    simp

/-- Multiply over fine inversions by taking a rectangular product over
the positions in each inverted pair of coarse segments. -/
theorem prod_segmentBlockPermutation_inversions {M : Type*} [CommMonoid M]
    (n k : Fin m → ℕ) (σ : Equiv.Perm (Fin m))
    (f : Fin (∑ i, (k i + 1)) × Fin (∑ i, (k i + 1)) → M) :
    ∏ ab ∈ permutationInversions _ (segmentBlockPermutation n k σ), f ab =
      ∏ ij ∈ permutationInversions m σ, ∏ c : Fin (k ij.1 + 1), ∏ d : Fin (k ij.2 + 1),
        f (segmentPosition k ⟨ij.1, c⟩, segmentPosition k ⟨ij.2, d⟩) := by
  classical
  simp_rw [← Fintype.prod_prod_type']
  rw [Finset.prod_sigma']
  symm
  refine Finset.prod_equiv (segmentPairPosition k) ?_ (fun _ _ => rfl)
  rintro ⟨⟨i, j⟩, ⟨c, d⟩⟩
  simp only [Finset.mem_sigma, Finset.mem_univ, and_true]
  exact (mem_segmentBlockPermutation_inversions_iff n k σ i j c d).symm

/-- The inverse reversal sends a segment position to the reversed index of the
same segment. -/
theorem segmentReversal_inv_segmentPosition
    (k : Fin m → ℕ) (i : Fin m) (c : Fin (k i + 1)) :
    (segmentReversal k)⁻¹ (segmentPosition k ⟨i, c⟩) = segmentPosition k ⟨i, c.rev⟩ := by
  change (segmentPosition k) ((Equiv.sigmaCongrRight fun _ => Fin.revPerm).symm
    ((segmentPosition k).symm (segmentPosition k ⟨i, c⟩))) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- The fine parameters can be put in nonincreasing order of real part by
acting with the inverse of the sorting permutation. -/
theorem exists_sort_segmentParameter (n k : Fin m → ℕ) (s : Fin m → ℂ) :
    ∃ w' : Equiv.Perm (Fin (∑ i, (k i + 1))),
      Antitone (fun j =>
        (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k s) j).re) := by
  let f : Fin (∑ i, (k i + 1)) → ℝᵒᵈ :=
    fun j => OrderDual.toDual (segmentParameter k s j).re
  refine ⟨Tuple.sort f, ?_⟩
  intro i j hij
  exact Tuple.monotone_sort f hij

end Langlands.NormalizedIntertwining
