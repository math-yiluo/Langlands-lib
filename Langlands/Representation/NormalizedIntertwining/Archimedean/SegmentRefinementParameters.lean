import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentRefinementOrdering

/-! # The real-part bounds on refined segment parameters -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean.SegmentRefinement

open GeneralLinear Geometric

set_option backward.isDefEq.respectTransparency false

variable {m : ℕ} {n : Fin m → ℕ} (k : Fin m → ℕ) {C : ∀ i, BlockShape (n i + 1)}
  (v : ∀ i, Fin (C i).length → ℝ) (s : Fin m → ℂ)

local notation "S₀" => segmentShape n k
local notation "P" => Equiv.Perm (Fin (∑ i, (k i + 1)))

/-- The parameter of the discrete factor in a given copy of a coarse segment. -/
def labelParameter (z : Label k C) : ℂ :=
  (((k z.1.1 : ℝ) / 2 - (z.2 : ℕ) : ℝ) : ℂ) + s z.1.1 + (v z.1.1 z.1.2 : ℂ)

/-- The refined parameter in the order of the permuted coarse blocks. -/
def copyParameter (p : P) (j : Fin (flatShape k C p).length) : ℂ :=
  labelParameter k v s (copyLabel k C p j)

private theorem labelParameter_eq_coarse (p : P) (z : Label k C) :
    labelParameter k v s z = permutedParameter (B := S₀) p (segmentParameter k s)
      (coarsePosition k C p z) + (v z.1.1 z.1.2 : ℂ) := by
  change _ = segmentParameter k s (p.symm (p (segmentPosition k ⟨z.1.1, z.2⟩))) + _
  rw [p.symm_apply_apply]
  unfold segmentParameter
  rw [(segmentPosition k).symm_apply_apply]
  rfl

@[simp]
theorem copyParameter_flatten (p : P) (j : Fin (S₀).length) (l : Fin ((refinement k C p) j).length) :
    copyParameter k v s p
      ((permutedShape S₀ p).flattenBlockEquiv (refinement k C p) ⟨j, l⟩) =
      permutedParameter (B := S₀) p (segmentParameter k s) j +
        (v ((segmentPosition k).symm (p⁻¹ j)).1 l : ℂ) := by
  rw [copyParameter, copyLabel_flatten, labelParameter_eq_coarse k v s p]
  have hp : coarsePosition k C p
      ⟨⟨((segmentPosition k).symm (p⁻¹ j)).1, l⟩, ((segmentPosition k).symm (p⁻¹ j)).2⟩ = j := by
    change p ((segmentPosition k) ((segmentPosition k).symm (p.symm j))) = j
    rw [(segmentPosition k).apply_symm_apply, p.apply_symm_apply]
  rw [hp]

private theorem shifted_gap_of_epsilon {ε x y a b : ℝ} (h : -ε < x - y)
    (ha : ε ≤ 1 - 2 * |a|) (hb : ε ≤ 1 - 2 * |b|) : -1 < x + a - (y + b) := by
  linarith [neg_abs_le a, le_abs_self b]

private theorem shifted_gap_of_abs {x a b : ℝ} (ha : |a| < 1 / 2) (hb : |b| < 1 / 2) :
    -1 < x + a - (x + b) := by
  linarith [(abs_lt.mp ha).1, (abs_lt.mp hb).2]

/-- Condition (a) gives the discrete-series gap after refining every coarse block.
For two factors from the same coarse block only the strict shift bounds are needed. -/
theorem copyParameter_gap (p : P) (ε : ℝ)
    (hv : ∀ i l, |v i l| < 1 / 2 ∧ ε ≤ 1 - 2 * |v i l|)
    (h : ∀ i j : Fin (S₀).length, i < j → -ε <
      (permutedParameter (B := S₀) p (segmentParameter k s) i -
        permutedParameter (B := S₀) p (segmentParameter k s) j).re) :
    ∀ i j : Fin (flatShape k C p).length, i < j →
      -1 < (copyParameter k v s p i - copyParameter k v s p j).re := by
  intro i j hij
  obtain ⟨x, rfl⟩ := (copyLabel k C p).symm.surjective i
  obtain ⟨y, rfl⟩ := (copyLabel k C p).symm.surjective j
  simp only [copyParameter, Equiv.apply_symm_apply, labelParameter_eq_coarse k v s p,
    Complex.sub_re, Complex.add_re, Complex.ofReal_re]
  rcases (copyPosition_lt_iff k C p x y).mp hij with hxy | ⟨hxy, -⟩
  · exact shifted_gap_of_epsilon (h _ _ hxy) (hv _ _).2 (hv _ _).2
  · rw [hxy]
    exact shifted_gap_of_abs (hv _ _).1 (hv _ _).1

/-- An earlier copy of the same coarse segment has larger real part after shifts by
less than one half in absolute value. -/
theorem labelParameter_pos_of_copy_lt (hv : ∀ i l, |v i l| < 1 / 2) {x y : Label k C}
    (hi : x.1.1 = y.1.1) (hc : x.2.val < y.2.val) :
    0 < (labelParameter k v s x - labelParameter k v s y).re := by
  simp only [labelParameter, Complex.sub_re, Complex.add_re, Complex.ofReal_re]
  have hd : (x.2.val : ℝ) + 1 ≤ (y.2.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hc
  have hk := congrArg (fun i => (k i : ℝ) / 2 + (s i).re) hi
  linarith [(abs_lt.mp (hv x.1.1 x.1.2)).1, (abs_lt.mp (hv y.1.1 y.1.2)).2]

/-- The initial endpoint of each shifted segment, before adding the complex centre
parameter contributed by its coarse segment. -/
def groupedStart (j : Fin (∑ i, (C i).length)) : ℝ :=
  let a := (factorPosition C).symm j
  v a.1 a.2 - (k a.1 : ℝ) / 2

/-- The coarse complex parameter repeated for each of its refined segments. -/
def groupedCentreParameter (j : Fin (∑ i, (C i).length)) : ℂ := s ((factorPosition C).symm j).1

/-- The shifted centre as it occurs in the discrete-series diagram. -/
def shiftedCentre (j : Fin (∑ i, (C i).length)) : ℂ :=
  groupedCentreParameter (C := C) s j +
    ((groupedStart k v j + (groupedCopies k C j : ℝ) / 2 : ℝ) : ℂ)

@[simp]
theorem shiftedCentre_factorPosition (a : Factor C) :
    shiftedCentre k v s (factorPosition C a) = s a.1 + (v a.1 a.2 : ℂ) := by
  unfold shiftedCentre groupedCentreParameter groupedStart groupedCopies
  dsimp only
  rw [Equiv.symm_apply_apply]
  simp

/-- The grouped parameter at the number of a label is that label's parameter. -/
theorem groupedParameter_apply (z : Label k C) :
    segmentParameter (groupedCopies k C) (shiftedCentre k v s) (groupedPosition k C z) =
      labelParameter k v s z := by
  have hp : (segmentPosition (groupedCopies k C)).symm (groupedPosition k C z) =
      groupedPair k C z := (segmentPosition (groupedCopies k C)).symm_apply_apply _
  unfold segmentParameter
  rw [hp]
  simp only [groupedPair_snd_val, groupedPair_fst, shiftedCentre_factorPosition, labelParameter,
    groupedCopies, Equiv.symm_apply_apply]
  ring

/-- Condition (c) gives the gap for the real parts of the shifted centres in grouped order. -/
theorem shiftedCentre_gap (ε : ℝ) (hv : ∀ i l, |v i l| < 1 / 2 ∧ ε ≤ 1 - 2 * |v i l|)
    (h : ∀ i j : Fin m, i < j → -ε < (s i - s j).re) :
    ∀ i j, i < j → -1 < (shiftedCentre k v s i - shiftedCentre k v s j).re := by
  intro i j hij
  obtain ⟨a, rfl⟩ := (factorPosition C).surjective i
  obtain ⟨b, rfl⟩ := (factorPosition C).surjective j
  simp only [shiftedCentre_factorPosition, Complex.sub_re, Complex.add_re, Complex.ofReal_re]
  rcases (BlockShape.finSigmaFinEquiv_lt_iff a b).mp hij with hab | ⟨hab, -⟩
  · exact shifted_gap_of_epsilon (h _ _ hab) (hv _ _).2 (hv _ _).2
  · rw [congrArg (fun i => (s i).re) hab]
    exact shifted_gap_of_abs (hv _ _).1 (hv _ _).1

end Langlands.NormalizedIntertwining.Archimedean.SegmentRefinement
