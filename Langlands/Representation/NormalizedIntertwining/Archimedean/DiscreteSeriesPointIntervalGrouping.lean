import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointSuffixReversal
import Langlands.Representation.NormalizedIntertwining.Archimedean.LabelledInducingData
import Langlands.Representation.NormalizedIntertwining.SegmentReversalGeometry

/-! # Grouping a contiguous segment in a fine block induction -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private def intervalLengths {m : ℕ} (start extra : ℕ) (i : Fin m) : ℕ :=
  if i.val = start then extra else 0

private theorem sum_range_intervalLengths (start extra q : ℕ) :
    ∑ i ∈ Finset.range q, ((if i = start then extra else 0) + 1) =
      q + if start < q then extra else 0 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ, ih]
    split_ifs <;> omega

private theorem sum_intervalLengths {m : ℕ} (start extra : ℕ) {q : ℕ} (hq : q ≤ m) :
    ∑ i : Fin q, (intervalLengths (m := m) start extra (Fin.castLE hq i) + 1) =
      q + if start < q then extra else 0 :=
  (Fin.sum_univ_eq_sum_range (fun i => (if i = start then extra else 0) + 1) q).trans
    (sum_range_intervalLengths start extra q)

private theorem intervalPosition_val {m : ℕ} (start extra : ℕ)
    (i : Fin m) (j : Fin (intervalLengths start extra i + 1)) :
    (segmentPosition (intervalLengths start extra) ⟨i, j⟩).val =
      i.val + j.val + (if start < i.val then extra else 0) := by
  rw [segmentPosition, finSigmaFinEquiv_apply, sum_intervalLengths]
  dsimp only
  omega

variable {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F}

/-- A contiguous interval of copies of one block at consecutive decreasing exponents
can be grouped as one segment, with every other position a singleton segment. -/
def DiscreteSeriesIntervalGroupingFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  ∀ (N : ℕ) (B : BlockShape N) (π : Blocks F B) (s : Fin B.length → ℂ),
    (∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S (π i) x) →
    ∀ (start extra : ℕ) (h : start + (extra + 1) ≤ B.length),
    let b : Fin B.length := ⟨start, by omega⟩
    (∀ j : Fin B.length, start ≤ j.val → j.val < start + (extra + 1) →
      B.size j = B.size b ∧ HEq (π j) (π b) ∧ s j = s b - ((j.val - start : ℕ) : ℂ)) →
    ∃ (m : ℕ) (n k : Fin m → ℕ) (δ : ∀ i, Block F (n i + 1)) (t : Fin m → ℂ),
      (∀ i, (δ i).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S (δ i) x) ∧
      m = B.length - extra ∧ k = intervalLengths start extra ∧
      (∑ i, (k i + 1) * (n i + 1)) = N ∧ HEq (segmentShape n k) B ∧
      HEq (segmentBlocks k δ) π ∧ HEq (segmentParameter k t) s ∧
      HEq (segmentReversal k) (reverseInterval start (extra + 1) h)

set_option maxHeartbeats 1500000 in
private theorem intervalGrouping : DiscreteSeriesIntervalGroupingFor F S := by
  intro N B π s hπ start extra h b hc
  let m := B.length - extra
  let k := intervalLengths (m := m) start extra
  have hm : start < m := by dsimp [m]; omega
  have hlen : (∑ i : Fin m, (k i + 1)) = B.length := by
    have he := sum_intervalLengths (m := m) start extra (q := m) le_rfl
    simpa [k, hm, m, Nat.sub_add_cancel (show extra ≤ B.length by omega)] using he
  let e := segmentPosition k
  let e' := e.trans (finCongr hlen)
  let first (i : Fin m) := e' ⟨i, 0⟩
  have hpos (i : Fin m) (j : Fin (k i + 1)) :
      (e' ⟨i, j⟩).val = i.val + j.val + (if start < i.val then extra else 0) :=
    intervalPosition_val start extra i j
  have hb (i : Fin m) (hi : i.val = start) : first i = b := by
    apply Fin.ext
    change (e' ⟨i, 0⟩).val = start
    rw [hpos]
    simp [hi]
  let n (i : Fin m) := B.size (first i) - 1
  have hn (i : Fin m) : n i + 1 = B.size (first i) :=
    Nat.sub_add_cancel (B.positive _)
  let δ (i : Fin m) : Block F (n i + 1) := cast (congrArg (Block F) (hn i).symm) (π (first i))
  have hδeq (i : Fin m) : HEq (δ i) (π (first i)) := cast_heq _ _
  have hδ (i : Fin m) : (δ i).IsIrreducibleAdmissible ∧
      ∃ x : ℝ, IsDiscreteSeriesBlock S (δ i) x := by
    have transfer {d d' : ℕ} (hd : d = d') {x : Block F d} {y : Block F d'}
        (he : HEq x y) (hx : x.IsIrreducibleAdmissible ∧ ∃ t : ℝ, IsDiscreteSeriesBlock S x t) :
        y.IsIrreducibleAdmissible ∧ ∃ t : ℝ, IsDiscreteSeriesBlock S y t := by
      subst d'
      obtain rfl := eq_of_heq he
      exact hx
    exact transfer (hn i).symm (hδeq i).symm (hπ (first i))
  let t (i : Fin m) : ℂ := s (first i) - ((k i : ℝ) / 2 : ℝ)
  have hslot (i : Fin m) (j : Fin (k i + 1)) :
      B.size (e' ⟨i, j⟩) = B.size (first i) ∧ HEq (π (e' ⟨i, j⟩)) (π (first i)) ∧
      s (e' ⟨i, j⟩) = s (first i) - (j.val : ℂ) := by
    by_cases hi : i.val = start
    · have hval : (e' ⟨i, j⟩).val = start + j.val := by rw [hpos]; simp [hi]
      have hj : j.val < extra + 1 := by simpa [k, intervalLengths, hi] using j.isLt
      have hdata := hc (e' ⟨i, j⟩) (by omega) (by omega)
      rw [hb i hi]
      simpa only [hval, Nat.add_sub_cancel_left] using hdata
    · have hj : j.val = 0 := by
        have := j.isLt
        simp only [k, intervalLengths, hi, ite_false, zero_add] at this
        omega
      obtain rfl : j = 0 := Fin.ext hj
      simp [first]
  obtain ⟨hrank, hshape, hblocks, hparameter⟩ := inducingData_heq_of_labels
    (B := segmentShape n k) (B' := B) (π := segmentBlocks k δ) (π' := π)
    (s := segmentParameter k t) (s' := s) e e' (fun _ => rfl)
    (fun ⟨i, j⟩ => by
      change n (e.symm (e ⟨i, j⟩)).1 + 1 = _
      rw [e.symm_apply_apply, hn]
      exact (hslot i j).1.symm)
    (fun ⟨i, j⟩ => by
      change HEq (δ (e.symm (e ⟨i, j⟩)).1) _
      rw [e.symm_apply_apply]
      exact (hδeq i).trans (hslot i j).2.1.symm)
    (fun ⟨i, j⟩ => by
      change (((k (e.symm (e ⟨i, j⟩)).1 : ℝ) / 2 -
          ((e.symm (e ⟨i, j⟩)).2.val : ℝ) : ℝ) : ℂ) + t (e.symm (e ⟨i, j⟩)).1 = _
      rw [e.symm_apply_apply, (hslot i j).2.2]
      simp only [t, Complex.ofReal_sub, Complex.ofReal_natCast]
      ring)
  refine ⟨m, n, k, δ, t, hδ, rfl, rfl, hrank, hshape, hblocks, hparameter, ?_⟩
  apply finPermutation_heq_of_val hlen
  intro p
  obtain ⟨⟨i, j⟩, rfl⟩ := e.surjective p
  change (segmentReversal k (segmentPosition k ⟨i, j⟩)).val =
    (reverseInterval start (extra + 1) h (e' ⟨i, j⟩)).val
  rw [segmentReversal_position, reverseInterval_apply_val, hpos]
  change (e' ⟨i, j.rev⟩).val = _
  by_cases hi : i.val = start
  · have hj : j.val < extra + 1 := by simpa [k, intervalLengths, hi] using j.isLt
    have hrev : (e' ⟨i, j.rev⟩).val = start + j.rev.val := by
      rw [hpos]
      simp [hi]
    have hki : k i = extra := by simp [k, intervalLengths, hi]
    rw [hrev, Fin.val_rev]
    simp only [hi, lt_self_iff_false, ite_false, add_zero]
    rw [ite_eq_left (by omega : start ≤ start + j.val ∧ start + j.val < start + (extra + 1))]
    omega
  · have hj : j.val = 0 := by
      have := j.isLt
      simp only [k, intervalLengths, hi, ite_false, zero_add] at this
      omega
    rw [hpos, Fin.val_rev]
    simp only [k, intervalLengths, hi, ite_false, zero_add, hj]
    split_ifs <;> omega

/-- Contiguous segment grouping for the two archimedean fields. -/
def DiscreteSeriesIntervalGroupingStatement : Prop :=
  DiscreteSeriesIntervalGroupingFor ℝ realParameterSystem ∧
    DiscreteSeriesIntervalGroupingFor ℂ complexParameterSystem

theorem discreteSeriesIntervalGrouping : DiscreteSeriesIntervalGroupingStatement :=
  ⟨intervalGrouping, intervalGrouping⟩

end Langlands.NormalizedIntertwining.Archimedean
