import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! # Induction along a compact interval

`interval_induction`: a relation `P u v` between points `u ≤ v` of `[a, b]` which holds for all
pairs close to any given point and which is transitive (`P u v` and `P v w` give `P u w`) holds
for `(a, b)`. The proof considers the supremum `c` of the points `x` with `P a x`, and extends
from a point close to `c` past `c` by the local hypothesis at `c`. -/

set_option autoImplicit false

namespace Langlands.Analysis.SeveralComplex.CartanCube

theorem interval_induction {a b : ℝ} (hab : a ≤ b) (P : ℝ → ℝ → Prop)
    (hloc : ∀ t ∈ Set.Icc a b, ∃ δ > 0, ∀ u v, a ≤ u → u ≤ v → v ≤ b → t - δ < u →
      v < t + δ → P u v)
    (hglue : ∀ u v w, a ≤ u → u ≤ v → v ≤ w → w ≤ b → P u v → P v w → P u w) : P a b := by
  let S : Set ℝ := {x | a ≤ x ∧ x ≤ b ∧ (x = a ∨ P a x)}
  have haS : a ∈ S := ⟨le_rfl, hab, Or.inl rfl⟩
  have hSne : S.Nonempty := ⟨a, haS⟩
  have hSbdd : BddAbove S := ⟨b, fun x hx => hx.2.1⟩
  have hac : a ≤ sSup S := le_csSup hSbdd haS
  have hcb : sSup S ≤ b := csSup_le hSne fun x hx => hx.2.1
  obtain ⟨δ, hδ, hP⟩ := hloc (sSup S) ⟨hac, hcb⟩
  obtain ⟨x, hxS, hx⟩ := exists_lt_of_lt_csSup hSne (show sSup S - δ < sSup S by linarith)
  have hxc : x ≤ sSup S := le_csSup hSbdd hxS
  have hcv : sSup S ≤ min (sSup S + δ / 2) b := le_min (by linarith) hcb
  have hvb : min (sSup S + δ / 2) b ≤ b := min_le_right _ _
  have hvlt : min (sSup S + δ / 2) b < sSup S + δ := by
    have := min_le_left (sSup S + δ / 2) b
    linarith
  have hPxv : P x (min (sSup S + δ / 2) b) :=
    hP x _ hxS.1 (hxc.trans hcv) hvb hx hvlt
  have hPav : P a (min (sSup S + δ / 2) b) := by
    rcases hxS.2.2 with hxa | hPx
    · rw [hxa] at hPxv
      exact hPxv
    · exact hglue a x _ le_rfl hxS.1 (hxc.trans hcv) hvb hPx hPxv
  have hvc : min (sSup S + δ / 2) b ≤ sSup S :=
    le_csSup hSbdd ⟨hac.trans hcv, hvb, Or.inr hPav⟩
  rcases min_choice (sSup S + δ / 2) b with h | h
  · rw [h] at hvc
    linarith
  · rw [h] at hPav
    exact hPav

end Langlands.Analysis.SeveralComplex.CartanCube
