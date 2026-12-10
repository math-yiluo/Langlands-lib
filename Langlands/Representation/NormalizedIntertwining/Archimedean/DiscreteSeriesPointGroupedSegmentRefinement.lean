import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointInternalPermutation
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointIntervalRefinement
import Langlands.Representation.NormalizedIntertwining.SegmentReversalGeometry

/-! # Regrouping consecutive segments for induction in stages -/

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.Geometric

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {m start extra : ℕ} (n k : Fin m → ℕ) (h : start + (extra + 1) ≤ m)

/-- Group an interval of whole segments into one coarse block. -/
abbrev groupedSegmentShape : BlockShape (∑ i, (k i + 1) * (n i + 1)) :=
  intervalCoarseShape (segmentBlockShape n k) h

/-- The original index of a segment inside its group. -/
abbrev groupedSegmentIndex (i : Fin (groupedSegmentShape n k h).length)
    (j : Fin ((intervalRefinement (segmentBlockShape n k) h) i).length) : Fin m :=
  intervalRefinementLabel (segmentBlockShape n k) h ⟨i, j⟩

/-- Inside each group, use the consecutive fine model of its segment list. -/
def groupedSegmentRefinement : BlockRefinement (groupedSegmentShape n k h) := fun i =>
  segmentShape (n ∘ groupedSegmentIndex n k h i) (k ∘ groupedSegmentIndex n k h i)

private abbrev GroupedSegmentTriple :=
  (i : Fin (groupedSegmentShape n k h).length) ×
    (j : Fin ((intervalRefinement (segmentBlockShape n k) h) i).length) ×
      Fin (k (groupedSegmentIndex n k h i j) + 1)

private def groupedFineLabel : GroupedSegmentTriple n k h ≃
    Fin ((groupedSegmentShape n k h).flatten (groupedSegmentRefinement n k h)).length :=
  (Equiv.sigmaCongrRight fun i => segmentPosition (k ∘ groupedSegmentIndex n k h i)).trans
    ((groupedSegmentShape n k h).flattenBlockEquiv (groupedSegmentRefinement n k h))

private def originalFineLabel : GroupedSegmentTriple n k h ≃ Fin (segmentShape n k).length :=
  ((Equiv.sigmaAssoc fun i j => Fin (k (groupedSegmentIndex n k h i j) + 1)).symm.trans
    (Equiv.sigmaCongrLeft (β := fun j => Fin (k j + 1))
      (intervalRefinementLabel (segmentBlockShape n k) h))).trans (segmentPosition k)

private theorem groupedSegmentIndex_lt_iff
    (q q' : Σ i : Fin (groupedSegmentShape n k h).length,
      Fin ((intervalRefinement (segmentBlockShape n k) h) i).length) :
    groupedSegmentIndex n k h q.1 q.2 < groupedSegmentIndex n k h q'.1 q'.2 ↔
      q.1 < q'.1 ∨ (q.1 = q'.1 ∧ q.2.val < q'.2.val) :=
  BlockShape.finSigmaFinEquiv_lt_iff q q'

private theorem groupedFineLabel_lt_of_originalFineLabel_lt
    (p p' : GroupedSegmentTriple n k h)
    (hlt : originalFineLabel n k h p < originalFineLabel n k h p') :
    groupedFineLabel n k h p < groupedFineLabel n k h p' := by
  let C := groupedSegmentShape n k h
  let R := groupedSegmentRefinement n k h
  rcases p with ⟨i, j, l⟩
  rcases p' with ⟨i', j', l'⟩
  change (segmentPosition k ⟨groupedSegmentIndex n k h i j, l⟩) <
    (segmentPosition k ⟨groupedSegmentIndex n k h i' j', l'⟩) at hlt
  apply (C.flattenBlockEquiv_lt_iff R _ _).mpr
  rcases (BlockShape.finSigmaFinEquiv_lt_iff _ _).mp hlt with hm | ⟨hm, hf⟩
  · rcases (groupedSegmentIndex_lt_iff n k h ⟨i, j⟩ ⟨i', j'⟩).mp hm with hi | ⟨hi, hj⟩
    · exact Or.inl hi
    · change i = i' at hi
      subst i'
      exact Or.inr ⟨rfl, (BlockShape.finSigmaFinEquiv_lt_iff _ _).mpr (Or.inl hj)⟩
  · have hp : (⟨i, j⟩ : Σ u : Fin C.length,
        Fin ((intervalRefinement (segmentBlockShape n k) h) u).length) = ⟨i', j'⟩ :=
      (intervalRefinementLabel (segmentBlockShape n k) h).injective hm
    have hi := congrArg Sigma.fst hp
    change i = i' at hi
    subst i'
    have hj : j = j' := eq_of_heq (Sigma.mk.inj_iff.mp hp).2
    subst j'
    exact Or.inr ⟨rfl, (BlockShape.finSigmaFinEquiv_lt_iff _ _).mpr (Or.inr ⟨rfl, hf⟩)⟩

private theorem groupedFineLength :
    ((groupedSegmentShape n k h).flatten (groupedSegmentRefinement n k h)).length =
      (segmentShape n k).length := by
  simpa only [Fintype.card_fin] using
    Fintype.card_congr ((groupedFineLabel n k h).symm.trans (originalFineLabel n k h))

private theorem groupedFineLabel_val (p : GroupedSegmentTriple n k h) :
    (groupedFineLabel n k h p).val = (originalFineLabel n k h p).val := by
  let e := groupedFineLabel n k h
  let f := originalFineLabel n k h
  let g : Fin (segmentShape n k).length → Fin (segmentShape n k).length :=
    fun t => Fin.cast (groupedFineLength n k h) (e (f.symm t))
  have hg : StrictMono g := by
    intro a b hab
    apply groupedFineLabel_lt_of_originalFineLabel_lt
    simpa only [f, Equiv.apply_symm_apply] using hab
  have heq : g (f p) = f p := le_antisymm hg.apply_le hg.le_apply
  simpa only [g, Fin.val_cast, Equiv.symm_apply_apply, e, f] using congrArg Fin.val heq

private theorem groupedFineRank (p : GroupedSegmentTriple n k h) :
    ((groupedSegmentShape n k h).flatten (groupedSegmentRefinement n k h)).size
      (groupedFineLabel n k h p) = (segmentShape n k).size (originalFineLabel n k h p) := by
  obtain ⟨i, u, v⟩ := p
  let C := groupedSegmentShape n k h
  let R := groupedSegmentRefinement n k h
  change (C.flatten R).size (C.flattenBlockEquiv R
    ⟨i, segmentPosition (k ∘ groupedSegmentIndex n k h i) ⟨u, v⟩⟩) =
    (segmentShape n k).size (segmentPosition k ⟨groupedSegmentIndex n k h i u, v⟩)
  rw [C.flatten_size_flattenBlockEquiv R]
  change n (groupedSegmentIndex n k h i
    ((segmentPosition (k ∘ groupedSegmentIndex n k h i)).symm
      (segmentPosition (k ∘ groupedSegmentIndex n k h i) ⟨u, v⟩)).1) + 1 =
    n ((segmentPosition k).symm (segmentPosition k ⟨groupedSegmentIndex n k h i u, v⟩)).1 + 1
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- Flattening the interval of whole segments preserves all fine positions and ranks. -/
theorem groupedSegmentRefinement_flatten :
    (groupedSegmentShape n k h).flatten (groupedSegmentRefinement n k h) = segmentShape n k := by
  refine BlockShape.ext_of_size (groupedFineLength n k h) fun j => ?_
  obtain ⟨p, rfl⟩ := (groupedFineLabel n k h).surjective j
  rw [show Fin.cast (groupedFineLength n k h) (groupedFineLabel n k h p) =
    originalFineLabel n k h p from Fin.ext (groupedFineLabel_val n k h p)]
  exact groupedFineRank n k h p

/-- Inside a group reverse each of its segments in its own positions. -/
def groupedSegmentReversal (i : Fin (groupedSegmentShape n k h).length) :
    Equiv.Perm (Fin ((groupedSegmentRefinement n k h) i).length) :=
  segmentReversal (k ∘ groupedSegmentIndex n k h i)

variable {F : Type} [RCLike F] (π : ∀ i, Block F (n i + 1)) (μ : Fin m → ℂ)

/-- The repeated segment blocks at the fine positions inside each group. -/
def groupedSegmentBlocks (i : Fin (groupedSegmentShape n k h).length) :
    Blocks F ((groupedSegmentRefinement n k h) i) :=
  segmentBlocks (n := n ∘ groupedSegmentIndex n k h i) _ (fun j => π (groupedSegmentIndex n k h i j))

/-- Use the full fine parameters within each group and the zero outer parameter. -/
noncomputable def groupedSegmentParameter (i : Fin (groupedSegmentShape n k h).length) :
    Fin ((groupedSegmentRefinement n k h) i).length → ℂ :=
  segmentParameter (k ∘ groupedSegmentIndex n k h i) (μ ∘ groupedSegmentIndex n k h i)

/-- The regrouped inducing data with zero coarse parameter give the original fine data. -/
theorem groupedSegmentRefinement_inducingData :
    let C := groupedSegmentShape n k h
    let R := groupedSegmentRefinement n k h
    HEq (flattenedBlocks (B := C) (S := R) (groupedSegmentBlocks n k h π))
      (segmentBlocks k π) ∧
    HEq (complexRefinedParameter C R (groupedSegmentParameter n k h μ) 0)
      (segmentParameter k μ) := by
  intro C R
  let e := groupedFineLabel n k h
  let e' := originalFineLabel n k h
  have hdata := inducingData_heq_of_labels (F := F)
    (π := flattenedBlocks (B := C) (S := R) (groupedSegmentBlocks n k h π))
    (π' := segmentBlocks k π) (s := complexRefinedParameter C R (groupedSegmentParameter n k h μ) 0)
    (s' := segmentParameter k μ) e e' (groupedFineLabel_val n k h) (groupedFineRank n k h) ?_ ?_
  · exact hdata.2.2
  · rintro ⟨i, j, l⟩
    let q := (⟨i, segmentPosition (k ∘ groupedSegmentIndex n k h i) ⟨j, l⟩⟩ :
      Σ b : Fin C.length, Fin (R b).length)
    change HEq (groupedSegmentBlocks n k h π ((C.flattenBlockEquiv R).symm
      (C.flattenBlockEquiv R q)).1 ((C.flattenBlockEquiv R).symm (C.flattenBlockEquiv R q)).2)
      (π ((segmentPosition k).symm (segmentPosition k ⟨groupedSegmentIndex n k h i j, l⟩)).1)
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    change HEq (π (groupedSegmentIndex n k h i
      ((segmentPosition (k ∘ groupedSegmentIndex n k h i)).symm
        (segmentPosition (k ∘ groupedSegmentIndex n k h i) ⟨j, l⟩)).1))
      (π (groupedSegmentIndex n k h i j))
    rw [Equiv.symm_apply_apply]
  · rintro ⟨i, j, l⟩
    let q := (⟨i, segmentPosition (k ∘ groupedSegmentIndex n k h i) ⟨j, l⟩⟩ :
      Σ b : Fin C.length, Fin (R b).length)
    change (0 : ℂ) + groupedSegmentParameter n k h μ ((C.flattenBlockEquiv R).symm
      (C.flattenBlockEquiv R q)).1 ((C.flattenBlockEquiv R).symm (C.flattenBlockEquiv R q)).2 =
      segmentParameter k μ (segmentPosition k ⟨groupedSegmentIndex n k h i j, l⟩)
    rw [Equiv.symm_apply_apply, zero_add]
    change segmentParameter (k ∘ groupedSegmentIndex n k h i) (μ ∘ groupedSegmentIndex n k h i)
      (segmentPosition (k ∘ groupedSegmentIndex n k h i) ⟨j, l⟩) = _
    unfold segmentParameter
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rfl

set_option maxHeartbeats 1600000 in
/-- The local reversals flatten to the reversal within every original segment. -/
theorem groupedSegmentRefinement_reversal :
    HEq (internalRefinementPermutation (groupedSegmentShape n k h)
      (groupedSegmentRefinement n k h) (groupedSegmentReversal n k h)) (segmentReversal k) := by
  apply finPermutation_heq_of_val (groupedFineLength n k h)
  intro d
  obtain ⟨⟨i, j, l⟩, rfl⟩ := (groupedFineLabel n k h).surjective d
  rw [show Fin.cast (groupedFineLength n k h) (groupedFineLabel n k h ⟨i, j, l⟩) =
    originalFineLabel n k h ⟨i, j, l⟩ from Fin.ext (groupedFineLabel_val n k h _)]
  let C := groupedSegmentShape n k h
  let R := groupedSegmentRefinement n k h
  change (internalRefinementPermutation C R (groupedSegmentReversal n k h)
    (C.flattenBlockEquiv R ⟨i, segmentPosition (k ∘ groupedSegmentIndex n k h i) ⟨j, l⟩⟩)).val =
    (segmentReversal k (segmentPosition k ⟨groupedSegmentIndex n k h i j, l⟩)).val
  rw [internalRefinementPermutation_apply, segmentReversal_position]
  change (C.flattenBlockEquiv R ⟨i, segmentReversal (k ∘ groupedSegmentIndex n k h i)
    (segmentPosition (k ∘ groupedSegmentIndex n k h i) ⟨j, l⟩)⟩).val = _
  rw [segmentReversal_position]
  exact groupedFineLabel_val n k h ⟨i, j, l.rev⟩

/-- Grouping consecutive whole segments preserves the fine shape and reversal. -/
def DiscreteSeriesGroupedSegmentRefinementStatement : Prop :=
  ∀ (m start extra : ℕ) (n k : Fin m → ℕ) (h : start + (extra + 1) ≤ m),
    (groupedSegmentShape n k h).flatten (groupedSegmentRefinement n k h) = segmentShape n k ∧
    HEq (internalRefinementPermutation (groupedSegmentShape n k h)
      (groupedSegmentRefinement n k h) (groupedSegmentReversal n k h)) (segmentReversal k)

theorem discreteSeriesGroupedSegmentRefinement :
    DiscreteSeriesGroupedSegmentRefinementStatement :=
  fun _ _ _ n k h => ⟨groupedSegmentRefinement_flatten n k h, groupedSegmentRefinement_reversal n k h⟩

end Langlands.NormalizedIntertwining.Archimedean
