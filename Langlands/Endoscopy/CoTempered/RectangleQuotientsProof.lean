import Langlands.Endoscopy.CoTempered.RectangleOrdered
import Langlands.Representation.Classification.TadicSpehHeads

/-! # Two transposed Tadić rectangles as spanning cuspidal quotients -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedOperators

open _root_.CategoryTheory GeneralLinear Langlands.Classification PadicField.TopologicalData
  RectangleWords

universe u v

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {T : F.TopologicalData}
  (ρ : T.CuspidalDatum.{max u v,u}) {a b d m : ℕ}

private theorem segment_base (hd : 0 < d) (hs : b + d = a + 2) (j : Fin b) :
    (spehSegments ρ d b hd j).base = (ρ.twist (-(a : ℝ) / 2)).twist (j.rev.val : ℝ) := by
  have h₁ : (b : ℝ) + d = a + 2 := by exact_mod_cast hs
  have h₂ : (j.rev.val : ℝ) + 1 + j.val = b := by
    exact_mod_cast (show j.rev.val + 1 + j.val = b by rw [Fin.val_rev]; omega)
  simp only [spehSegments, tadicCenteredSegment, Segment.twist, CuspidalDatum.twist_twist]
  congr 1
  linarith

private theorem exists_data (hb : 0 < b) (hd : 0 < d) (hs : b + d = a + 2)
    {n : ℕ} (hn : n = b * (d * ρ.rank)) :
    ∃ D : T.SegmentProductDatum.{max u v,u} n,
      D.multisegment = tadicMultisegment ρ b d hd ∧ D.IsPrecedenceOrdered ∧
      D.HasSegmentHeads ∧ D.length = b ∧ (∀ j, (D.segments j).length = d) ∧
      ∀ j, (D.segments j).base = (ρ.twist (-(a : ℝ) / 2)).twist (j.rev.val : ℝ) := by
  subst n
  exact ⟨tadicSpehSegmentDatum ρ hd b hb, tadicSpehSegmentDatum_multisegment ρ hd b hb,
    tadicSpehSegmentDatum_isPrecedenceOrdered ρ hd b hb,
    tadicSpehSegmentDatum_hasSegmentHeads ρ hd b hb, rfl, fun _ => rfl, segment_base ρ hd hs⟩

set_option maxHeartbeats 900000 in
private theorem tadic_spanning (hb : 0 < b) (hd : 0 < d) (hs : b + d = a + 2)
    (hm : b * d = m) (x : Fin m → ℕ)
    (hx : ∀ (j : Fin b) (i : Fin d) (k : Fin m), k.val = i.val + d * j.val →
      x k = j.rev.val + i.val) :
    letI := T.topology
    let M := tadicMultisegment ρ b d hd
    let W := word (ρ.twist (-(a : ℝ) / 2)) x
    ∃ A : SmoothRep.{0,u,max u v} ℂ (GeneralLinear (m * ρ.rank) F.Carrier),
      (List.ofFn W.label : Multiset _) = M.cuspidalContent ∧ OrderedModel M A ∧
      SpanningQuotient W.induced A ∧
      ∀ Y : SmoothRep.{0,u,max u v} ℂ (GeneralLinear (m * ρ.rank) F.Carrier),
        M.IsLanglandsHead Y → SpanningQuotient W.induced Y := by
  let := T.topology
  have hn : m * ρ.rank = b * (d * ρ.rank) := by rw [← hm, Nat.mul_assoc]
  obtain ⟨D, he, ho, hh, hl, hlen, hbase⟩ := exists_data ρ hb hd hs hn
  have hmodel : OrderedModel (tadicMultisegment ρ b d hd) D.induced :=
    ⟨D, he, ho, hh, ⟨Iso.refl _⟩⟩
  have hx' : ∀ (j : Fin D.length) (i : Fin d) (k : Fin m), k.val = i.val + d * j.val →
      x k = j.rev.val + i.val := by rw [hl]; exact hx
  obtain ⟨hc, hq, hf⟩ := ordered_spanning (ρ.twist (-(a : ℝ) / 2)) x D hbase hlen
    (by rw [hl, hm]) hx' hd (hm ▸ Nat.mul_pos hb hd) hh
  refine ⟨D.induced, by rw [← he]; exact hc, hmodel, hq, fun Y hY => ?_⟩
  obtain ⟨-, q, hsurj, -⟩ := hmodel.head hY
  exact hf Y q hsurj

private theorem opposite_rows (a : ℕ) (i : Fin (a+a)) :
    let W := word (ρ.twist (-(a : ℝ) / 2)) (rows (a := a))
    ∃ s : ℝ, W.label i = ρ.twist s ∧ W.label i.rev = ρ.twist (-s) := by
  have h : (rows i : ℝ) + rows i.rev = a := by exact_mod_cast rows_reflect i
  refine ⟨(rows i : ℝ) + -(a : ℝ) / 2, ?_, ?_⟩
  · simp only [word, CuspidalDatum.twist_twist]
  · simp only [word, CuspidalDatum.twist_twist]
    congr 1
    linarith

set_option maxHeartbeats 1200000 in
/-- The two long rows and their reversed word give the three spanning maps. -/
theorem rectangleQuotients : RectangleQuotientsStatement.{u,v} := by
  intro p hp E n a _hn ha D
  let := D.topology
  intro ρ _hρ M N X Y hX hY
  have hn : n = (a+a) * ρ.rank := by
    have h := tadicMultisegment_rank_eq_of_isLanglandsHead (ρ := ρ) (d := 2) (hn := ha) hX
    rw [h, ← Nat.mul_assoc, two_mul]
  subst n
  obtain ⟨A, hc, hA, hq, -⟩ := tadic_spanning ρ (b := 2) (by decide) ha
    (Nat.add_comm 2 a) (two_mul a) (rows (a := a)) (fun j i k hk => by
      rw [show k = ⟨i.val + a * j.val, by rw [← hk]; exact k.isLt⟩ from Fin.ext hk]
      exact rows_entry j i)
  obtain ⟨B, -, hB, hq', hy⟩ := tadic_spanning ρ ha (d := 2) (by decide)
    (a := a) rfl (mul_two a) (columns (a := a)) (fun j i k hk => by
      rw [show k = ⟨i.val + 2 * j.val, by rw [← hk]; exact k.isLt⟩ from Fin.ext hk]
      exact columns_entry j i)
  let R := ρ.twist (-(a : ℝ) / 2)
  obtain ⟨e⟩ := word_reverse_rows_iso_columns R a
  exact ⟨word R (rows (a := a)), A, B, hc, opposite_rows ρ a, hA, hB,
    hq, spanning_precomp e hq', spanning_precomp e (hy Y hY)⟩

end Langlands.Endoscopy.CoTempered.MixedOperators
