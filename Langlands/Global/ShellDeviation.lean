import Langlands.Global.ValuationShell

/-! # Summable errors from the first valuation shells -/

noncomputable section

open Filter
open scoped Classical

namespace Langlands.Global.IdealCount

universe u v

/-- Valuation one in a single coordinate, and zero in all the other coordinates. -/
def firstOrder {W : Type u} (i : W) : W → ℕ := fun j => if j = i then 1 else 0

/-- A sufficient condition for summability of local absolute deviations.
Only the zero vector and single-coordinate first orders need pointwise lower bounds. -/
def ShellDeviationStatement : Prop :=
  ∀ {V : Type v} (W : V → Type u) [∀ v, Fintype (W v)]
    (q : ∀ v, W v → ℝ) (H : ∀ v, (W v → ℕ) → ℝ) (m t : V → ℝ) (M : ℝ),
    (∀ v i, 0 ≤ q v i) → (∀ v i, q v i ≤ 1 / 2) →
    (∃ B : ℕ, ∀ v, Fintype.card (W v) ≤ B) →
    (∀ v, HasSum (fun b => H v b * shellMass (q v) b) (m v)) →
    (∀ v, 0 < m v) → HasProd m M → M ≠ 0 →
    Summable (fun v => t v ^ 2) →
    (∀ᶠ v in cofinite, 0 ≤ t v ∧ (∀ b, 0 ≤ H v b) ∧ 1 ≤ H v 0 ∧
      ∀ i, q v i ≤ t v ∧ q v i * (1 - H v (firstOrder i)) ≤ t v ^ 2) →
    Summable (fun v => ∑' b, ‖(H v b - 1) * shellMass (q v) b‖)

end Langlands.Global.IdealCount
