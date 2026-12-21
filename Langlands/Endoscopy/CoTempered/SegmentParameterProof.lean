import Langlands.Endoscopy.CoTempered.SegmentParameter
import Langlands.Endoscopy.CoTempered.StandardParameterProof

/-! # Characters under the positive and central parts of a multisegment -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Parameter Parameter.LocalKind StandardParameter StandardModules
open Langlands.LocalFactor CommonClosure
open scoped Classical

universe u g r l
namespace SegmentParameters
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {c : Option (QuadraticWeilLift F E)}
    (A : SegmentParameters S c)

private def weighted (s : HalfSegment Λ) : ℝ × Piece F E := (s.mid / (2 : ℝ), A.piece s)

private theorem central_piece (d : HalfMultisegment Λ) :
    zeroPart (d.map A.weighted) = (centralPart d).map A.piece := by
  induction d using Multiset.induction_on with
  | empty => simp [centralPart, zeroPart]
  | @cons s d ih =>
    by_cases h : s.mid = 0 <;> simp [centralPart, zeroPart, weighted, h] at ih ⊢ <;> exact ih

private theorem positive_character (d : HalfMultisegment Λ) (z : weilSubgroup F E × SL₂) :
    total ((S.positive d).map A.piece) z = total (positivePart c (d.map A.weighted)) z := by
  induction d using Multiset.induction_on with
  | empty => simp [total, positive, positivePart]
  | @cons s d ih =>
    have hn : (s.mid : ℝ) / 2 < 0 ↔ s.mid < 0 := by
      rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2), zero_mul]
      simp
    rcases lt_trichotomy s.mid 0 with h | h | h
    · simp [total, positive, positivePart, weighted, h, h.ne, hn, piece, A.dual s h] at ih ⊢
      exact ih
    · simp [total, positive, positivePart, weighted, h] at ih ⊢
      exact ih
    · simp [total, positive, positivePart, weighted, h.ne', hn, not_lt.mpr h.le] at ih ⊢
      exact ih

end SegmentParameters
open SegmentParameters

theorem segmentParameter : SegmentParameterStatement.{u,g,r,l} := by
  intro p _ F E Λ S c A d m b a a' n n' β τ τ' φ φ' hβ hτ hφ hφ'
  have hb : Realizes β ((d.map A.weighted).map Prod.snd) := by
    rw [Multiset.map_map]
    exact hβ
  have ht : Realizes τ' (⟨a, τ⟩ ::ₘ paired c (zeroPart (d.map A.weighted))) := by
    rw [A.central_piece]
    exact hτ
  apply difference c _ _ hb ht hφ
  intro z
  unfold Standard at hφ'
  rw [hφ'.character_eq, Multiset.map_cons, Multiset.sum_cons, Multiset.map_add, add_comm (m.map _)]
  change character τ' z + total _ z = _
  rw [paired_total, paired_total]
  have ha (x y : Multiset (Piece F E)) (t : weilSubgroup F E × SL₂) :
      total (x + y) t = total x t + total y t := by simp [total]
  simp only [ha, A.positive_character]

end Langlands.Endoscopy.CoTempered
