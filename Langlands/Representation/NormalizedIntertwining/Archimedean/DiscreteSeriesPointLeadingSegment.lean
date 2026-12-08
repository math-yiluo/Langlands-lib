import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointOrder
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointSuffixChain
import Langlands.Representation.NormalizedIntertwining.SegmentReversalGeometry

/-!
# The permutation on the remaining segments

When the first segment has maximal upper endpoint, extracting that segment
leaves the other entries in fine-source order. The residual permutation fixes the
first segment and its inversions among the other entries come from increasing
pairs of fine-source indices.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear

private theorem position_eq_of_predecessors {r : ℕ} (a b : Equiv.Perm (Fin r))
    (p : Fin r) (h : ∀ q, a q < a p ↔ b q < b p) : a p = b p := by
  let e := (a.symm.trans b).subtypeEquiv
    (p := fun j : Fin r => j.val < (a p).val) (q := fun j : Fin r => j.val < (b p).val)
    (fun j => by simpa [Equiv.trans_apply] using h (a.symm j))
  apply Fin.ext
  exact (Fintype.card_fin_lt_of_le (a p).isLt.le).symm.trans
    ((Fintype.card_congr e).trans (Fintype.card_fin_lt_of_le (b p).isLt.le))

private theorem segmentPosition_zero_val {m : ℕ} (k : Fin (m + 1) → ℕ)
    (a : Fin (k 0 + 1)) : (segmentPosition k ⟨0, a⟩).val = a.val := by
  simp [segmentPosition]

/-- The permutation taking the extracted first segment and the remaining fine
source to segment order with the entries of each segment reversed. -/
def segmentLeadingRemainder {m : ℕ} (k : Fin (m + 1) → ℕ) (μ : Fin (m + 1) → ℂ)
    (u : Equiv.Perm (Fin (∑ i, (k i + 1)))) :
    Equiv.Perm (Fin (∑ i, (k i + 1))) :=
  segmentReversal k * u * (segmentSuffixStage k μ u 0 0)⁻¹

/-- The residual permutation fixes the first segment. Its inversions have
nonnegative real differences in the fine parameter after extraction. -/
def DiscreteSeriesLeadingSegmentRemainderStatement : Prop :=
  ∀ (m : ℕ) (k : Fin (m + 1) → ℕ) (μ : Fin (m + 1) → ℂ)
    (u : Equiv.Perm (Fin (∑ i, (k i + 1)))),
    (∀ i, (μ i).re + (k i : ℝ) / 2 ≤ (μ 0).re + (k 0 : ℝ) / 2) →
    Antitone (fun j => (segmentParameter k μ (u j)).re) →
    let e := segmentSuffixStage k μ u 0 0
    let v := segmentLeadingRemainder k μ u
    (∀ j, j.val < k 0 + 1 → v j = j) ∧
    (∀ p ∈ permutationInversions _ v,
      0 ≤ (segmentParameter k μ (u (e⁻¹ p.1)) -
        segmentParameter k μ (u (e⁻¹ p.2))).re)

theorem discreteSeries_leadingSegmentRemainder : DiscreteSeriesLeadingSegmentRemainderStatement := by
  intro m k μ u hmax horder e v
  let C := Finset.univ.image (segmentSuffixEntry k u 0)
  let f := segmentReversal k * u
  have he : e = segmentSuffixPosition 0 C := segmentSuffixStage_zero k μ u 0 hmax
  have hv : v = f * e⁻¹ := rfl
  have hf (a : Fin (k 0 + 1)) :
      f (segmentSuffixEntry k u 0 a) = segmentPosition k ⟨0, a.rev⟩ := by
    simp [f, segmentSuffixEntry, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
  have hC (p : Fin (∑ i, (k i + 1))) : p ∈ C ↔ (f p).val < k 0 + 1 := by
    constructor
    · intro hp
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hp
      rw [hf, segmentPosition_zero_val]
      exact a.rev.isLt
    · intro hp
      let a : Fin (k 0 + 1) := ⟨(f p).val, hp⟩
      refine Finset.mem_image.mpr ⟨a.rev, Finset.mem_univ _, f.injective ?_⟩
      apply Fin.ext
      rw [hf, Fin.rev_rev, segmentPosition_zero_val]
  have hprev {p} (hp : p ∈ C) (q : Fin (∑ i, (k i + 1))) : e q < e p ↔ f q < f p := by
    rw [he, segmentSuffixPosition_zero_lt_iff]
    by_cases hq : q ∈ C
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hq
      have hmono : StrictMono (segmentSuffixEntry k u 0) :=
        strictMono_segmentIndices_of_antitone k μ u horder 0
      rw [hf, hf]
      simp only [hp, hq, not_true_eq_false, true_and, false_and, and_false, false_or, or_false,
        hmono.lt_iff_lt, segmentPosition, BlockShape.finSigmaFinEquiv_lt_iff, lt_self_iff_false,
        Fin.val_fin_lt, Fin.rev_lt_rev]
    · have hnot : ¬ f q < f p := by
        intro h
        exact hq ((hC q).mpr (lt_trans h ((hC p).mp hp)))
      simp [hp, hq, hnot]
  have hpos {p} (hp : p ∈ C) : e p = f p := position_eq_of_predecessors e f p (hprev hp)
  constructor
  · intro j hj
    let p := f.symm j
    have hfp : f p = j := f.apply_symm_apply j
    have hp : p ∈ C := (hC p).mpr (by rw [hfp]; exact hj)
    have hep : e p = j := (hpos hp).trans hfp
    rw [hv, Equiv.Perm.mul_apply, ← hep, Equiv.Perm.inv_def, Equiv.symm_apply_apply, hpos hp]
  · intro p hp
    rw [mem_permutationInversions_iff, hv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply] at hp
    let a := e⁻¹ p.1
    let b := e⁻¹ p.2
    have hold : e a < e b := by simpa [a, b, Equiv.Perm.inv_def] using hp.1
    have hnew : f b < f a := hp.2
    have ha : a ∉ C := fun ha => (not_lt_of_gt hold) ((hprev ha b).mpr hnew)
    have hb : b ∉ C := fun hb => (not_lt_of_gt hnew) ((hprev hb a).mp hold)
    have hab : a < b := by
      simpa [he, segmentSuffixPosition_zero_lt_iff, ha, hb] using hold
    rw [Complex.sub_re]
    exact sub_nonneg.mpr (horder hab.le)

end Langlands.NormalizedIntertwining.Archimedean
