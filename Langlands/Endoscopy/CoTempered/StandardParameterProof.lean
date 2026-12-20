import Langlands.Endoscopy.CoTempered.StandardBlockSum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-! # The character calculation for rearrangement of classical Langlands data -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Parameter Parameter.LocalKind Langlands.LocalFactor CommonClosure

universe u
namespace StandardParameter
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F} {n : ℕ}

def total (m : Multiset (Piece F E)) (t : weilSubgroup F E × SL₂) : ℂ :=
  (m.map fun x => character x.2 t).sum

variable (c : Option (QuadraticWeilLift F E))

def arg (t : weilSubgroup F E × SL₂) : weilSubgroup F E × SL₂ :=
  match c with
  | none => (t.1⁻¹, t.2⁻¹)
  | some s => ((s.action t.1)⁻¹, t.2⁻¹)

theorem reflect_character (φ : LRep nonarchimedean (weilSubgroup F E) n)
    (t : weilSubgroup F E × SL₂) :
    character (reflect c φ) t = character φ (arg c t) := by
  cases c with
  | none =>
    change Matrix.trace ((φ.val t)⁻¹).val.transpose = Matrix.trace (φ.val t⁻¹).val
    rw [Matrix.trace_transpose, map_inv]
  | some s =>
    change Matrix.trace ((φ.val (s.action t.1, t.2))⁻¹).val.transpose =
      Matrix.trace (φ.val ((s.action t.1, t.2)⁻¹)).val
    rw [Matrix.trace_transpose, map_inv]

private theorem double_arg (φ : LRep nonarchimedean (weilSubgroup F E) n)
    (t : weilSubgroup F E × SL₂) : character φ (arg c (arg c t)) = character φ t := by
  cases c with
  | none => simp [arg]
  | some s =>
    let z : LSource nonarchimedean (weilSubgroup F E) := (s.square, 1)
    have he : arg (some s) (arg (some s) t) = z⁻¹ * t * z := by
      change (((s.action (s.action t.1)⁻¹)⁻¹, (t.2⁻¹)⁻¹) : weilSubgroup F E × SL₂) =
        ((s.square⁻¹ * t.1 * s.square, (1 : SL₂)⁻¹ * t.2 * 1))
      simp [s.action_action]
    rw [he, character, map_mul, map_mul, map_inv]
    exact Matrix.trace_units_conj' (φ.val z) (φ.val t).val

theorem paired_total (m : Multiset (Piece F E)) (t : weilSubgroup F E × SL₂) :
    total (paired c m) t = total m t + total m (arg c t) := by
  simp [total, paired, Multiset.map_map, reflect_character]

private theorem split_total (d : Multiset (ℝ × Piece F E)) (t : weilSubgroup F E × SL₂) :
    total (paired c (zeroPart d)) t + total (paired c (positivePart c d)) t =
      total (paired c (d.map Prod.snd)) t := by
  induction d using Multiset.induction_on with
  | empty => simp [total, zeroPart, positivePart, paired]
  | @cons x d ih =>
    rw [paired_total, paired_total, paired_total] at ih ⊢
    rcases lt_trichotomy x.1 0 with h | h | h
    · simp [total, zeroPart, positivePart, h.ne, h, reflect_character, double_arg] at ih ⊢
      linear_combination ih
    · simp [total, zeroPart, positivePart, h] at ih ⊢
      linear_combination ih
    · simp [total, zeroPart, positivePart, h.ne', not_lt.mpr h.le] at ih ⊢
      linear_combination ih

/-- The calculation needs only the character of the rearranged sum, so opposite
segments may use isomorphic choices of representatives. -/
theorem difference (d : Multiset (ℝ × Piece F E)) (m : Multiset (Piece F E))
    {b a a' n' : ℕ} {β : LRep nonarchimedean (weilSubgroup F E) b}
    {τ : LRep nonarchimedean (weilSubgroup F E) a}
    {τ' : LRep nonarchimedean (weilSubgroup F E) a'}
    {φ : LRep nonarchimedean (weilSubgroup F E) n}
    {φ' : LRep nonarchimedean (weilSubgroup F E) n'}
    (hβ : Realizes β (d.map Prod.snd))
    (hτ : Realizes τ' (⟨a, τ⟩ ::ₘ paired c (zeroPart d)))
    (hφ : Realizes φ (⟨a, τ⟩ ::ₘ paired c m))
    (hφ' : ∀ t, character φ' t = character τ' t + total (paired c (positivePart c d + m)) t)
    (t : weilSubgroup F E × SL₂) :
    character φ' t - character φ t = character β t + character (reflect c β) t := by
  have hsum := split_total c d t
  rw [paired_total c (d.map Prod.snd)] at hsum
  rw [hφ', hφ.character_eq, reflect_character, hβ.character_eq, hβ.character_eq,
    Multiset.map_cons, Multiset.sum_cons]
  change character τ' t + total (paired c (positivePart c d + m)) t -
    (character τ t + total (paired c m) t) = total (d.map Prod.snd) t + total (d.map Prod.snd) (arg c t)
  rw [hτ.character_eq, Multiset.map_cons, Multiset.sum_cons, ← hsum]
  simp only [paired, total, Multiset.map_add, Multiset.sum_add]
  abel

end StandardParameter
open StandardParameter

theorem standardParameter : StandardParameterStatement.{u} := by
  intro p hp F E c d m b a a' n n' β τ τ' φ φ' hβ hτ hφ hφ'
  apply difference c d m hβ hτ hφ
  intro t
  rw [hφ'.character_eq, Multiset.map_cons, Multiset.sum_cons]
  rfl

end Langlands.Endoscopy.CoTempered
