import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointSuffix
import Langlands.Representation.NormalizedIntertwining.SegmentDiagram
import Mathlib.Order.Prod.Lex.Basic

/-!
# Ordering the segments and entries in a discrete-series diagram

The archimedean linkage condition requires both endpoints of a segment to
exceed the corresponding endpoints of the other by at least one, in one of
the two orientations. The strict strip for the centers prevents this
separation on inversions of the dominance ordering. The real parts in an
ordered fine source also determine the relative order of each segment's
entries.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear

variable {m r : ℕ}

/-- The necessary endpoint inequalities for the archimedean linkage condition
of Mœglin–Waldspurger, §I.7, with the discrete-series parameter term dropped. -/
def SegmentEndpointsSeparated (a b a' b' : ℝ) : Prop :=
  (a' + 1 ≤ a ∧ b' + 1 ≤ b) ∨ (a + 1 ≤ a' ∧ b + 1 ≤ b')

/-- The permutation listing segments by decreasing upper endpoint, using
decreasing lower endpoint to order segments with the same upper endpoint. -/
def segmentDominanceSort (lower upper : Fin m → ℝ) : Equiv.Perm (Fin m) :=
  Tuple.sort fun i => toLex (-upper i, -lower i)

theorem segmentDominanceSort_inversion_not_endpoints_separated
    (lower upper : Fin m → ℝ)
    (hcenter : ∀ i j, i < j →
      -1 < (lower i + upper i) / 2 - (lower j + upper j) / 2)
    {p : Fin m × Fin m} (hp : p ∈ permutationInversions m (segmentDominanceSort lower upper)) :
    let τ := segmentDominanceSort lower upper
    ¬ SegmentEndpointsSeparated (lower (τ p.1)) (upper (τ p.1))
      (lower (τ p.2)) (upper (τ p.2)) := by
  let τ := segmentDominanceSort lower upper
  change p ∈ permutationInversions m τ at hp
  have ⟨hp₁, hp₂⟩ := (mem_permutationInversions_iff m τ p).mp hp
  have hsort : Antitone (upper ∘ τ) := by
    intro i j hij
    apply neg_le_neg_iff.mp
    exact Prod.Lex.monotone_fst_ofLex (Tuple.monotone_sort
      (fun l => toLex (-upper l, -lower l)) hij)
  have hupper : upper (τ p.2) ≤ upper (τ p.1) := hsort hp₁.le
  have hmid := hcenter (τ p.2) (τ p.1) hp₂
  change ¬ SegmentEndpointsSeparated (lower (τ p.1)) (upper (τ p.1))
    (lower (τ p.2)) (upper (τ p.2))
  rintro (⟨hl, hu⟩ | ⟨_, hu⟩)
  · linarith
  · linarith

/-- Condition (c) for the segment centers gives the endpoint restriction on
the exchanges used to put the segments in dominance order. -/
theorem segmentDominanceSort_inversion_of_centerStrip
    (k : Fin m → ℕ) {μ : Fin m → ℂ}
    (hcenter : ∀ i j, i < j → -1 < (μ i - μ j).re)
    {p : Fin m × Fin m}
    (hp : p ∈ permutationInversions m (segmentDominanceSort
      (fun i => (μ i).re - (k i : ℝ) / 2) (fun i => (μ i).re + (k i : ℝ) / 2))) :
    let lower := fun i => (μ i).re - (k i : ℝ) / 2
    let upper := fun i => (μ i).re + (k i : ℝ) / 2
    let τ := segmentDominanceSort lower upper
    ¬ SegmentEndpointsSeparated (lower (τ p.1)) (upper (τ p.1))
      (lower (τ p.2)) (upper (τ p.2)) := by
  refine segmentDominanceSort_inversion_not_endpoints_separated _ _ ?_ hp
  intro i j hij
  have h := hcenter i j hij
  rw [Complex.sub_re] at h
  linarith

/-- Arranging the fine source in decreasing order of real parts preserves
the relative order of the entries of each individual segment. -/
theorem strictMono_segmentIndices_of_antitone
    (k : Fin m → ℕ) (μ : Fin m → ℂ) (w' : Equiv.Perm (Fin (∑ i, (k i + 1))))
    (h : Antitone fun j => (segmentParameter k μ (w' j)).re) (i : Fin m) :
    StrictMono fun c : Fin (k i + 1) => w'⁻¹ (segmentPosition k ⟨i, c⟩) := by
  intro a b hab
  have hval : (a.val : ℝ) < (b.val : ℝ) := by
    exact_mod_cast hab
  by_contra! hle
  have hpar := h hle
  have hre (c : Fin (k i + 1)) :
      (segmentParameter k μ (w' (w'⁻¹ (segmentPosition k ⟨i, c⟩)))).re =
        (k i : ℝ) / 2 - c.val + (μ i).re := by
    rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, segmentParameter,
      Equiv.symm_apply_apply, Complex.add_re, Complex.ofReal_re]
  change (segmentParameter k μ (w' (w'⁻¹ (segmentPosition k ⟨i, a⟩)))).re ≤
    (segmentParameter k μ (w' (w'⁻¹ (segmentPosition k ⟨i, b⟩)))).re at hpar
  rw [hre a, hre b] at hpar
  linarith

/-- A remaining entry between the suffix cuts fails the endpoint inequalities
for linkage with the enlarged segment. -/
theorem segmentSuffixStep_not_endpoints_separated
    {level : Fin r → ℝ} (hlevel : Antitone level) {head i : Fin r} (lower : ℝ)
    (hc : segmentSuffixCut level (level head + 1) ≤ i.val)
    (hd : i.val < segmentSuffixCut level (level head)) :
    ¬ SegmentEndpointsSeparated lower (level head) (level i) (level i) := by
  have ⟨hge, hlt⟩ := segmentSuffixStep_between hlevel hc hd
  rintro (⟨_, hu⟩ | ⟨_, hu⟩)
  · linarith
  · exact (not_le_of_gt hlt) hu

end Langlands.NormalizedIntertwining.Archimedean
