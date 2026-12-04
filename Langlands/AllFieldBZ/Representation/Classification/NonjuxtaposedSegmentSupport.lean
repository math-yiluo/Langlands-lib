import Langlands.AllFieldBZ.Representation.Classification.SegmentContentShift

/-!
# The support obstruction for nonjuxtaposed segments

This is finite multiset bookkeeping. A Boolean records whether each segment
has lost its last member. If the positive unit twist of the residual content
is contained in the original content, every segment has been shortened.
-/

noncomputable section

namespace Langlands.AllFieldBZ.Classification.NonjuxtaposedSegmentSupport

open LocalFieldPackage.TopologicalData
open scoped BigOperators

universe uF uV

variable {F : LocalFieldPackage.{uF}} {T : F.TopologicalData}

/-- The full segment content, or its content after removing its final member.
A shortened singleton contributes the empty multiset. -/
def residualContent (Δ : T.Segment.{uV, uF}) (shorten : Bool) :
    Multiset T.CuspidalDatum.{uV, uF} :=
  if shorten then
    ((SegmentContentShift.lower Δ).map Segment.cuspidalContent).getD 0
  else Δ.cuspidalContent

/-- Sum the residual contents over all positions, retaining multiplicities. -/
def content {r : ℕ} (segments : Fin r → T.Segment.{uV, uF})
    (shorten : Fin r → Bool) : Multiset T.CuspidalDatum.{uV, uF} :=
  ∑ i, residualContent (segments i) (shorten i)

@[simp]
theorem residualContent_false (Δ : T.Segment.{uV, uF}) :
    residualContent Δ false = Δ.cuspidalContent := rfl

theorem residualContent_true_of_two_le (Δ : T.Segment.{uV, uF})
    (h : 2 ≤ Δ.length) :
    residualContent Δ true =
      (⟨Δ.base, Δ.length - 1, by omega⟩ : T.Segment.{uV, uF}).cuspidalContent := by
  simp [residualContent, SegmentContentShift.lower, h]

theorem residualContent_true_of_length_one (Δ : T.Segment.{uV, uF})
    (h : Δ.length = 1) : residualContent Δ true = 0 := by
  simp [residualContent, SegmentContentShift.lower, h]

/-- The residual shift identity for one segment. -/
theorem residualContent_map_twist_add_base (Δ : T.Segment.{uV, uF})
    (shorten : Bool) :
    (residualContent Δ shorten).map (CuspidalDatum.twist 1) + {Δ.base} =
      Δ.cuspidalContent + if shorten then 0 else {Δ.last.twist 1} := by
  cases shorten with
  | false => exact SegmentContentShift.content_map_twist_add_base Δ
  | true =>
    by_cases h : 2 ≤ Δ.length
    · simpa only [residualContent_true_of_two_le Δ h, Bool.false_eq_true,
        ↓reduceIte, add_zero] using SegmentContentShift.lower_content Δ h
    · have h1 : Δ.length = 1 := by have := Δ.length_pos; omega
      simp [residualContent_true_of_length_one Δ h1, Δ.cuspidalContent_of_length_one h1]

/-- Summing the residual shift identities leaves precisely the shifted ends of
the unshortened positions. -/
theorem content_map_twist_add_bases {r : ℕ}
    (segments : Fin r → T.Segment.{uV, uF}) (shorten : Fin r → Bool) :
    (content segments shorten).map (CuspidalDatum.twist 1) +
        (∑ i, ({(segments i).base} : Multiset T.CuspidalDatum.{uV, uF})) =
      (∑ i, (segments i).cuspidalContent) +
        ∑ i, if shorten i then 0 else {(segments i).last.twist 1} := by
  have hmap :
      (content segments shorten).map (CuspidalDatum.twist 1) =
        ∑ i, (residualContent (segments i) (shorten i)).map (CuspidalDatum.twist 1) := by
    exact map_sum (Multiset.mapAddMonoidHom (CuspidalDatum.twist 1)) _ _
  rw [hmap, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => residualContent_map_twist_add_base _ _

/-- An unshortened position forces its shifted end to be a segment beginning. -/
theorem exists_base_eq_last_twist {r : ℕ}
    (segments : Fin r → T.Segment.{uV, uF}) (shorten : Fin r → Bool)
    (h : (content segments shorten).map (CuspidalDatum.twist 1) ≤
      ∑ i, (segments i).cuspidalContent)
    (i : Fin r) (hi : shorten i = false) :
    ∃ j : Fin r, (segments j).base = (segments i).last.twist 1 := by
  have hle :
      (∑ j, (if shorten j then 0 else
        ({(segments j).last.twist 1} : Multiset T.CuspidalDatum.{uV, uF}))) ≤
      ∑ j, ({(segments j).base} : Multiset T.CuspidalDatum.{uV, uF}) := by
    apply le_of_add_le_add_left (a := ∑ j, (segments j).cuspidalContent)
    rw [← content_map_twist_add_bases]
    exact add_le_add h le_rfl
  have hend :
      ({(segments i).last.twist 1} : Multiset T.CuspidalDatum.{uV, uF}) ≤
      ∑ j, ({(segments j).base} : Multiset T.CuspidalDatum.{uV, uF}) := by
    apply le_trans _ hle
    have hs := Finset.single_le_sum
      (fun j (_ : j ∈ (Finset.univ : Finset (Fin r))) =>
        (show 0 ≤ if shorten j then 0 else
          ({(segments j).last.twist 1} : Multiset T.CuspidalDatum.{uV, uF}) from zero_le))
      (Finset.mem_univ i)
    simpa only [hi, Bool.false_eq_true, ↓reduceIte] using hs
  obtain ⟨j, _, hj⟩ := Multiset.mem_sum.mp (Multiset.singleton_le.mp hend)
  exact ⟨j, (Multiset.mem_singleton.mp hj).symm⟩

/-- The finite-support obstruction used in Zelevinsky's Proposition 4.3:
positive-twist support containment forces every position to be shortened. -/
theorem all_shortened_of_map_twist_le
    {r : ℕ} (segments : Fin r → T.Segment.{uV, uF}) (shorten : Fin r → Bool)
    (hsep : ∀ i j, (segments j).base ≠ (segments i).last.twist 1)
    (h : (content segments shorten).map (CuspidalDatum.twist 1) ≤
      ∑ i, (segments i).cuspidalContent) :
    ∀ i, shorten i = true := by
  intro i
  cases hi : shorten i with
  | true => rfl
  | false =>
    obtain ⟨j, hj⟩ := exists_base_eq_last_twist segments shorten h i hi
    exact (hsep i j hj).elim

/-- With each selected order either zero or its segment's rank, support
containment forces the sum of orders to be the sum of segment ranks. -/
theorem sum_orders_eq_sum_ranks
    {r : ℕ} (segments : Fin r → T.Segment.{uV, uF}) (shorten : Fin r → Bool)
    (hsep : ∀ i j, (segments j).base ≠ (segments i).last.twist 1)
    (h : (content segments shorten).map (CuspidalDatum.twist 1) ≤
      ∑ i, (segments i).cuspidalContent) :
    (∑ i, if shorten i then (segments i).rank else 0) =
      ∑ i, (segments i).rank := by
  have hall := all_shortened_of_map_twist_le segments shorten hsep h
  simp only [hall, ↓reduceIte]

end Langlands.AllFieldBZ.Classification.NonjuxtaposedSegmentSupport
