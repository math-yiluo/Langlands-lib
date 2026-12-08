import Langlands.Representation.NormalizedIntertwining.RefinementInversions
import Langlands.Representation.NormalizedIntertwining.GenericSegmentImageOrdering

/-! # Ordering the copies and factors of refined segments -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean.SegmentRefinement

open GeneralLinear Geometric

set_option backward.isDefEq.respectTransparency false

variable {m : ℕ} {n : Fin m → ℕ} (k : Fin m → ℕ) (C : ∀ i, BlockShape (n i + 1))

local notation "B" => segmentShape n k
local notation "P" => Equiv.Perm (Fin (∑ i, (k i + 1)))

/-- The factor list in a coarse block at the position specified by `p`. -/
abbrev refinement (p : P) : BlockRefinement (permutedShape B p) :=
  fun j => C ((segmentPosition k).symm (p⁻¹ j)).1

/-- The label of a refined segment, consisting of a coarse segment and its discrete factor. -/
abbrev Factor := Σ i : Fin m, Fin (C i).length

/-- The label of a refined block, with a copy index in its refined segment. -/
abbrev Label := Σ a : Factor C, Fin (k a.1 + 1)

/-- The labels indexed first by the copy of the coarse block, then by the factor. -/
def copyFactor : Label k C ≃ Σ z : (Σ i, Fin (k i + 1)), Fin (C z.1).length where
  toFun x := ⟨⟨x.1.1, x.2⟩, x.1.2⟩
  invFun x := ⟨⟨x.1.1, x.2⟩, x.1.2⟩
  left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl

abbrev flatShape (p : P) := (permutedShape B p).flatten (refinement k C p)

/-- Interpret the flattened list, formed by refining each permuted coarse block, by
remembering the segment, factor, and copy of each entry. -/
def copyLabel (p : P) : Fin (flatShape k C p).length ≃ Label k C :=
  ((permutedShape B p).flattenBlockEquiv (refinement k C p)).symm.trans
    ((Equiv.sigmaCongrLeft
      (β := fun j : Fin (B).length => Fin (C ((segmentPosition k).symm j).1).length) p.symm).trans
    ((Equiv.sigmaCongrLeft (β := fun z : (Σ i, Fin (k i + 1)) => Fin (C z.1).length)
      (segmentPosition k).symm).trans (copyFactor k C).symm))

/-- Consecutive numbering of the refined segments by their coarse segment and factor. -/
def factorPosition : Factor C ≃ Fin (∑ i, (C i).length) := finSigmaFinEquiv

/-- Length minus one of each refined segment in factor order. -/
abbrev groupedCopies (j : Fin (∑ i, (C i).length)) := k ((factorPosition C).symm j).1

/-- Rank minus one of the block making up each refined segment. -/
abbrev groupedRank (j : Fin (∑ i, (C i).length)) :=
  let a := (factorPosition C).symm j
  (C a.1).size a.2 - 1

/-- The factor and copy indices in the grouped enumeration. -/
def groupedPair : Label k C ≃ Σ j : Fin (∑ i, (C i).length), Fin (groupedCopies k C j + 1) :=
  (Equiv.sigmaCongrLeft (β := fun a : Factor C => Fin (k a.1 + 1))
    (factorPosition C).symm).symm

/-- Number the refined blocks in order of refined segment and then copy. -/
def groupedPosition : Label k C ≃ Fin (∑ j, (groupedCopies k C j + 1)) :=
  (groupedPair k C).trans (segmentPosition (groupedCopies k C))

/-- Move from the flattened order of the permuted coarse blocks to the order in which
copies of each factor are consecutive. -/
def toGrouped (p : P) : Equiv.Perm (Fin (flatShape k C p).length) :=
  let e := (copyLabel k C p).trans (groupedPosition k C)
  e.trans (finCongr (by simpa only [Fintype.card_fin] using (Fintype.card_congr e).symm))

/-- Reverse the copies in the segment of each refined factor. -/
def reverseLabel : Equiv.Perm (Label k C) := Equiv.sigmaCongrRight fun _ => Fin.revPerm

@[simp]
theorem copyLabel_flatten (p : P) (j : Fin (B).length) (l : Fin ((refinement k C p) j).length) :
    copyLabel k C p ((permutedShape B p).flattenBlockEquiv (refinement k C p) ⟨j, l⟩) =
      ⟨⟨((segmentPosition k).symm (p⁻¹ j)).1, l⟩, ((segmentPosition k).symm (p⁻¹ j)).2⟩ := by
  simp only [copyLabel, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

@[simp]
theorem groupedPair_fst (x : Label k C) : (groupedPair k C x).1 = factorPosition C x.1 := rfl

private theorem val_transport {α : Type*} (L : α → ℕ) {a b : α} (h : a = b) (x : Fin (L a)) :
    (h ▸ x : Fin (L b)).val = x.val := by
  cases h
  rfl

@[simp]
theorem groupedPair_snd_val (x : Label k C) : (groupedPair k C x).2.val = x.2.val :=
  val_transport (fun a : Factor C => k a.1 + 1)
    ((factorPosition C).symm_apply_apply x.1).symm x.2

/-- The natural order of consecutive refined segments is lexicographic in the coarse
segment, factor and copy. -/
theorem groupedPosition_lt_iff (x y : Label k C) :
    groupedPosition k C x < groupedPosition k C y ↔
      x.1.1 < y.1.1 ∨
        (x.1.1 = y.1.1 ∧ (x.1.2.val < y.1.2.val ∨
          (x.1.2.val = y.1.2.val ∧ x.2.val < y.2.val))) := by
  change (finSigmaFinEquiv (groupedPair k C x) : Fin (∑ j, (groupedCopies k C j + 1))) <
      finSigmaFinEquiv (groupedPair k C y) ↔ _
  rw [BlockShape.finSigmaFinEquiv_lt_iff]
  simp only [groupedPair_fst, groupedPair_snd_val]
  have he : factorPosition C x.1 = factorPosition C y.1 ↔
      x.1.1 = y.1.1 ∧ x.1.2.val = y.1.2.val := by
    constructor
    · intro h
      have hxy := (factorPosition C).injective h
      exact ⟨congrArg Sigma.fst hxy, congrArg (fun a : Factor C => a.2.val) hxy⟩
    · obtain ⟨⟨i, l⟩, c⟩ := x
      obtain ⟨⟨j, q⟩, d⟩ := y
      rintro ⟨h, hval⟩
      dsimp at h hval ⊢
      subst j
      rw [show l = q from Fin.ext hval]
  have hlt : factorPosition C x.1 < factorPosition C y.1 ↔
      x.1.1 < y.1.1 ∨ (x.1.1 = y.1.1 ∧ x.1.2.val < y.1.2.val) :=
    BlockShape.finSigmaFinEquiv_lt_iff _ _
  rw [he, hlt]
  tauto

/-- Reading positions before and after the transposition selects the same refined block. -/
theorem toGrouped_val (p : P) (j : Fin (flatShape k C p).length) :
    (toGrouped k C p j).val = (groupedPosition k C (copyLabel k C p j)).val := rfl

/-- The order on the coarse blocks before taking their refinements. -/
def coarsePosition (p : P) (x : Label k C) : Fin (B).length :=
  p (segmentPosition k ⟨x.1.1, x.2⟩)

/-- The indices in the flattened order are lexicographic in the coarse block position
and the factor index. -/
theorem copyPosition_lt_iff (p : P) (x y : Label k C) :
    (copyLabel k C p).symm x < (copyLabel k C p).symm y ↔
      coarsePosition k C p x < coarsePosition k C p y ∨
        (coarsePosition k C p x = coarsePosition k C p y ∧ x.1.2.val < y.1.2.val) := by
  let e := (permutedShape B p).flattenBlockEquiv (refinement k C p)
  -- Change only the labels used to compare the two numbered positions.
  have he (z : Label k C) : ∃ q, (copyLabel k C p).symm z = e q :=
    ⟨e.symm ((copyLabel k C p).symm z), (e.apply_symm_apply _).symm⟩
  obtain ⟨⟨i, l⟩, hi⟩ := he x
  obtain ⟨⟨j, h⟩, hj⟩ := he y
  have hx : x = copyLabel k C p (e ⟨i, l⟩) := by rw [← hi, Equiv.apply_symm_apply]
  have hy : y = copyLabel k C p (e ⟨j, h⟩) := by rw [← hj, Equiv.apply_symm_apply]
  rw [hi, hj, hx, hy]
  rw [BlockShape.flattenBlockEquiv_lt_iff, copyLabel_flatten, copyLabel_flatten]
  simp [coarsePosition, Equiv.Perm.inv_def]

/-- A permutation of coarse blocks carries each label to the same label in the new
flattened order. -/
theorem refinedPermutation_val (p σ : P) (x : Label k C) :
    (refinedPermutation (permutedShape B p) (refinement k C p) σ
      ((copyLabel k C p).symm x)).val = ((copyLabel k C (σ * p)).symm x).val := by
  let e := (permutedShape B p).flattenBlockEquiv (refinement k C p)
  let e' := (permutedShape B (σ * p)).flattenBlockEquiv (refinement k C (σ * p))
  let reindex := Equiv.sigmaCongrLeft (β := fun j : Fin (B).length =>
    Fin ((refinement k C p) j).length) σ.symm
  obtain ⟨⟨j, l⟩, hj⟩ := (reindex.trans e).surjective ((copyLabel k C p).symm x)
  have hp : (copyLabel k C p).symm x = e ⟨σ⁻¹ j, l⟩ := hj.symm
  have hq : (copyLabel k C (σ * p)).symm x = e' ⟨j, l⟩ := by
    apply (copyLabel k C (σ * p)).injective
    have hl := congrArg (copyLabel k C p) hp
    rw [Equiv.apply_symm_apply] at hl ⊢
    rw [copyLabel_flatten] at hl ⊢
    exact hl
  rw [hp, hq]
  exact refinedPermutation_apply_val (permutedShape B p) (refinement k C p) σ j l

@[simp]
theorem reverseLabel_fst (x : Label k C) : (reverseLabel k C x).1 = x.1 := rfl

@[simp]
theorem reverseLabel_snd (x : Label k C) : (reverseLabel k C x).2 = Fin.rev x.2 := rfl

@[simp]
theorem reverseLabel_reverseLabel (x : Label k C) : reverseLabel k C (reverseLabel k C x) = x := by
  obtain ⟨a, c⟩ := x
  change (⟨a, (Fin.rev c).rev⟩ : Label k C) = ⟨a, c⟩
  rw [Fin.rev_rev]

@[simp]
theorem coarsePosition_reverse (x : Label k C) :
    coarsePosition k C (segmentReversal k) x = coarsePosition k C 1 (reverseLabel k C x) := by
  obtain ⟨⟨i, l⟩, c⟩ := x
  change segmentReversal k (segmentPosition k ⟨i, c⟩) = segmentPosition k ⟨i, c.rev⟩
  simp [segmentReversal]

/-- In grouped order, reversing the segment acts by reversing the copy index of its label. -/
theorem groupedPosition_reverseLabel (x : Label k C) :
    segmentReversal (groupedCopies k C) (groupedPosition k C x) =
      groupedPosition k C (reverseLabel k C x) := by
  let e := segmentPosition (groupedCopies k C)
  change segmentReversal (groupedCopies k C) (e (groupedPair k C x)) =
    e (groupedPair k C (reverseLabel k C x))
  simp only [e, segmentReversal, Equiv.trans_apply, Equiv.symm_apply_apply]
  apply congrArg (segmentPosition (groupedCopies k C))
  apply Sigma.ext
  · simp
  · have hf : (groupedPair k C x).1 = (groupedPair k C (reverseLabel k C x)).1 := by simp
    apply (Fin.heq_ext_iff (congrArg (fun j => groupedCopies k C j + 1) hf)).mpr
    change (Fin.rev (groupedPair k C x).2).val = (groupedPair k C (reverseLabel k C x)).2.val
    simp only [Fin.val_rev, groupedPair_snd_val, reverseLabel_snd]
    rw [show groupedCopies k C (groupedPair k C x).1 = k x.1.1 by simp [groupedCopies]]
    rfl

private theorem finEquiv_val_of_strictMono {d e : ℕ} (f : Fin d ≃ Fin e) (hf : StrictMono f)
    (i : Fin d) : (f i).val = i.val := by
  have h : d = e := by simpa only [Fintype.card_fin] using Fintype.card_congr f
  subst e
  exact congrArg Fin.val (congrFun hf.eq_id i)

/-- Flattening the reversed coarse blocks in their new order gives the same positions as
reversing the copy labels in the original order. -/
theorem copyPosition_reverse_val (x : Label k C) :
    ((copyLabel k C (segmentReversal k)).symm x).val =
      ((copyLabel k C 1).symm (reverseLabel k C x)).val := by
  let f := (copyLabel k C (segmentReversal k)).trans
    ((reverseLabel k C).trans (copyLabel k C 1).symm)
  have hf : StrictMono f := by
    intro i j hij
    obtain ⟨x, rfl⟩ := (copyLabel k C (segmentReversal k)).symm.surjective i
    obtain ⟨y, rfl⟩ := (copyLabel k C (segmentReversal k)).symm.surjective j
    have h := (copyPosition_lt_iff k C (segmentReversal k) x y).mp hij
    simpa only [f, Equiv.trans_apply, Equiv.apply_symm_apply, copyPosition_lt_iff,
      coarsePosition_reverse, reverseLabel_fst] using h
  simpa only [f, Equiv.trans_apply, Equiv.apply_symm_apply] using
    (finEquiv_val_of_strictMono f hf ((copyLabel k C (segmentReversal k)).symm x)).symm

/-- Compare positions in the original coarse order before refining. -/
theorem coarsePosition_one_lt_iff (x y : Label k C) :
    coarsePosition k C 1 x < coarsePosition k C 1 y ↔
      x.1.1 < y.1.1 ∨ (x.1.1 = y.1.1 ∧ x.2.val < y.2.val) :=
  BlockShape.finSigmaFinEquiv_lt_iff (L := fun i => k i + 1) ⟨x.1.1, x.2⟩ ⟨y.1.1, y.2⟩

/-- Compare two copied blocks after refining in the original order. -/
theorem copyPosition_one_lt_iff (x y : Label k C) :
    (copyLabel k C 1).symm x < (copyLabel k C 1).symm y ↔
      x.1.1 < y.1.1 ∨
        (x.1.1 = y.1.1 ∧ (x.2.val < y.2.val ∨
          (x.2.val = y.2.val ∧ x.1.2.val < y.1.2.val))) := by
  have he : coarsePosition k C 1 x = coarsePosition k C 1 y ↔
      x.1.1 = y.1.1 ∧ x.2.val = y.2.val := by
    change segmentPosition k ⟨x.1.1, x.2⟩ = segmentPosition k ⟨y.1.1, y.2⟩ ↔ _
    rw [(segmentPosition k).injective.eq_iff]
    constructor
    · intro h
      exact ⟨congrArg (fun z : Σ i, Fin (k i + 1) => z.1) h,
        congrArg (fun z : Σ i, Fin (k i + 1) => z.2.val) h⟩
    · obtain ⟨⟨i, l⟩, c⟩ := x
      obtain ⟨⟨j, h⟩, d⟩ := y
      rintro ⟨hij, hcd⟩
      dsimp at hij hcd ⊢
      subst j
      rw [show c = d from Fin.ext hcd]
  rw [copyPosition_lt_iff, coarsePosition_one_lt_iff, he]
  tauto

/-- The grouped indexing on the ordinal of positions of a given flattened shape. -/
def groupedPositionIn (p : P) : Label k C ≃ Fin (flatShape k C p).length :=
  (copyLabel k C p).symm.trans (toGrouped k C p)

/-- The natural copy indexing on the ordinal of positions of a given flattened shape. -/
def copyPositionIn (p : P) : Label k C ≃ Fin (flatShape k C p).length :=
  let h : (flatShape k C 1).length = (flatShape k C p).length := by
    simpa only [Fintype.card_fin] using
      Fintype.card_congr ((copyLabel k C 1).trans (copyLabel k C p).symm)
  (copyLabel k C 1).symm.trans (finCongr h)

/-- Move a permuted coarse order back to the original order after refinement. -/
def toCopies (p : P) : Equiv.Perm (Fin (flatShape k C p).length) :=
  (copyLabel k C p).trans (copyPositionIn k C p)

/-- The blockwise reversal in the grouped enumeration, acting on the common ordinal. -/
def groupedReversal (p : P) : Equiv.Perm (Fin (flatShape k C p).length) :=
  (groupedPositionIn k C p).symm.trans ((reverseLabel k C).trans (groupedPositionIn k C p))

@[simp]
theorem groupedPositionIn_val (p : P) (x : Label k C) :
    (groupedPositionIn k C p x).val = (groupedPosition k C x).val := by
  simp [groupedPositionIn, toGrouped_val]

@[simp]
theorem copyPositionIn_val (p : P) (x : Label k C) :
    (copyPositionIn k C p x).val = ((copyLabel k C 1).symm x).val := rfl

/-- Refinement of a permutation restoring the original coarse order. -/
theorem refinedPermutation_toCopies (p σ : P) (hσ : σ * p = 1) :
    refinedPermutation (permutedShape B p) (refinement k C p) σ = toCopies k C p := by
  apply Equiv.ext
  intro j
  apply Fin.ext
  have h := refinedPermutation_val k C p σ (copyLabel k C p j)
  rw [Equiv.symm_apply_apply, hσ] at h
  simpa only [toCopies, Equiv.trans_apply, copyPositionIn_val] using h

/-- The permutation taking any coarse order to reversed copy order factors through the
grouped reversal. -/
theorem refinedPermutation_grouped (p σ : P) (hσ : σ * p = segmentReversal k) :
    refinedPermutation (permutedShape B p) (refinement k C p) σ =
      (toCopies k C p * (toGrouped k C p)⁻¹) * groupedReversal k C p * toGrouped k C p := by
  apply Equiv.ext
  intro j
  apply Fin.ext
  have h := refinedPermutation_val k C p σ (copyLabel k C p j)
  rw [Equiv.symm_apply_apply, hσ, copyPosition_reverse_val] at h
  have hh (x : Label k C) : toGrouped k C p ((copyLabel k C p).symm x) =
      groupedPositionIn k C p x := rfl
  have hrev : groupedReversal k C p (toGrouped k C p j) =
      groupedPositionIn k C p (reverseLabel k C (copyLabel k C p j)) := by
    simp [groupedReversal, groupedPositionIn]
  simp only [Equiv.Perm.mul_apply, hrev, ← hh, Equiv.Perm.inv_def, Equiv.symm_apply_apply,
    toCopies, Equiv.trans_apply, Equiv.apply_symm_apply, copyPositionIn_val]
  exact h

end Langlands.NormalizedIntertwining.Archimedean.SegmentRefinement
