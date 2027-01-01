import Langlands.Endoscopy.TwistedAubert.WeylTrace
import Langlands.Representation.Aubert.WholeTargetBooleanInterval
import Langlands.Representation.Aubert.ActualCutComplex
import Langlands.Representation.Geometric.PointwiseJacquetCoefficientProof
import Langlands.Representation.Geometric.StandardIntersectionsProof
import Langlands.Representation.Geometric.ClosedSubgroupDefinitions
import Langlands.Representation.Exponents.GeometricExcessBranchFromUpper
import Langlands.Group.GL.PermutationConjugateUnipotent

/-! # Ascent cuts of a whole double coset -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert
open GeneralLinear Geometric Geometric.TypeASolomon
open Aubert Aubert.WholeTarget
universe u

variable {n : ℕ} (B : BlockShape n) (w : MinimalRepresentatives B B)

/-- Cuts where the inverse permutation is increasing across the boundary.
Erasing one of them preserves minimality. -/
def ascentCuts : Finset (Fin (n - 1)) := B.cuts \ permutationDescents w.val.symm

theorem mem_ascentCuts_iff (i : Fin (n - 1)) : i ∈ ascentCuts B w ↔
    i ∈ B.cuts ∧ IsMinimalRepresentative B (ActualCutComplex.shape (B.cuts.erase i)) w.val := by
  let C := ActualCutComplex.shape (B.cuts.erase i)
  have hC : C.cuts = B.cuts.erase i := (BlockShape.cutEquiv n).apply_symm_apply _
  rw [ascentCuts, Finset.mem_sdiff]
  constructor
  · rintro ⟨hi, hd⟩
    refine ⟨hi, w.property.1, (inverseIncreasing_iff C w.val).mpr ?_⟩
    intro e he
    rw [hC, Finset.mem_erase]
    exact ⟨fun heq => hd (heq ▸ he), (inverseIncreasing_iff B w.val).mp w.property.2 e he⟩
  · rintro ⟨hi, hm⟩
    refine ⟨hi, fun hd => ?_⟩
    have h := (inverseIncreasing_iff C w.val).mp hm.2 i hd
    rw [hC] at h
    exact Finset.notMem_erase _ _ h

/-- If the interval of admissible cuts has no removable cut at the original
shape, the fixed-permutation cancellation criterion forces reversal. -/
theorem reversal_of_no_ascent (hw : whole w) (he : ascentCuts B w = ∅) :
    w.val = B.reversePermutation.symm := by
  obtain ⟨hinc, hadj, _, hsub⟩ := (wholeTarget_iff_interval B B w.val).mp ⟨w.property, hw⟩
  have hc : B.cuts = allowedCuts B w.val := Finset.eq_of_subset_of_card_le hsub (by
    rw [allowedCuts_card B w.val hadj, B.cuts_card])
  rw [← reversal_eq_reversePermutation_symm]
  apply eq_reversal B hinc
  intro e hd
  have h : e ∈ blockEdgeImages B w.val := by
    by_contra hne
    have hb : e ∈ B.cuts := by
      rw [hc, allowedCuts, Finset.mem_compl]
      exact hne
    have hmem : e ∈ ascentCuts B w := Finset.mem_sdiff.mpr ⟨hb, hd⟩
    rw [he] at hmem
    exact Finset.notMem_empty _ hmem
  obtain ⟨i, hi, hval⟩ := (mem_blockEdgeImages B w.val e).mp h
  exact ⟨i, hi, hval, by rw [hval, hadj i hi]⟩

/-- Inside a coarser target block the inverse permutation is increasing.
Wholeness keeps coordinates on opposite sides of an original cut in
distinct source blocks, so conjugation detects the required zero entries. -/
theorem stabilizer_le_of_whole (F : Type u) [Field F] (hw : whole w)
    (C : BlockShape n) (hm : IsMinimalRepresentative B C w.val) :
    orbitStabilizer (B.parabolic F) (C.parabolic F) (permutation n F w.val) ≤
      (B.parabolic F).subgroupOf (C.parabolic F) := by
  intro q hq
  apply (mem_parabolic_iff_blockIndex F B q.val).mpr
  intro a b hab
  have hba : b < a := lt_of_not_ge fun h => hab.not_ge (blockIndex_monotone B h)
  rcases (blockIndex_monotone C hba.le).lt_or_eq with hlt | he
  · exact (mem_parabolic_iff_blockIndex F C q.val).mp q.property a b hlt
  have hi := lt_of_sameBlock C (w := w.val.symm) hm.2 hba he
  have hs : blockIndex B (w.val.symm b) < blockIndex B (w.val.symm a) := by
    refine lt_of_le_of_ne (blockIndex_monotone B hi.le) ?_
    intro h
    have h' := (((intersection_eq_iff B B B w.val).mp hw _ _).mp h).2
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h'
    exact hab.ne h'
  let x := permutation n F w.val
  have hx : x⁻¹ * q.val * x ∈ B.parabolic F := by
    change x⁻¹ * q.val * (x⁻¹)⁻¹ ∈ B.parabolic F at hq
    rwa [inv_inv] at hq
  have hz := (mem_parabolic_iff_blockIndex F B _).mp hx _ _ hs
  rw [permutation_inv_conj_entry, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hz
  exact hz

/-- A whole cell for a symmetric shape is the open cell or admits a
single-cut coarsening with stabilizer still contained in the original parabolic. -/
theorem whole_ascent (F : Type u) [Field F] {n : ℕ} (B : BlockShape n) (hB : B.reverse = B)
    (w : MinimalRepresentatives B B) (hw : whole w) :
    let P := B.parabolic F
    let a := permutation n F w.val
    cosetOrbit P P a ⊆ cosetOrbit P P (B.reverseMatrix F) ∨
      ∃ i ∈ B.cuts, let C := ActualCutComplex.shape (B.cuts.erase i)
        IsMinimalRepresentative B C w.val ∧ orbitStabilizer P (C.parabolic F) a ≤
          P.subgroupOf (C.parabolic F) := by
  intro P a
  rcases (ascentCuts B w).eq_empty_or_nonempty with he | ⟨i, hi⟩
  · left
    have hr := GeometricExcessBranch.reverse_reversePermutation B
    rw [hB] at hr
    have ha : a = B.reverseMatrix F := congrArg (permutation n F)
      ((reversal_of_no_ascent B w hw he).trans hr.symm)
    rw [ha]
  · obtain ⟨hb, hm⟩ := (mem_ascentCuts_iff B w i).mp hi
    exact Or.inr ⟨i, hb, hm, stabilizer_le_of_whole B w F hw _ hm⟩

end Langlands.Endoscopy.TwistedAubert
