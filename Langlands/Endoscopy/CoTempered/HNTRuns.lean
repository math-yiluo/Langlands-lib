import Langlands.Endoscopy.CoTempered.MixedPoints

/-! # The two GL derivative strings of Lemma 7.1.3 -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.MoeglinWaldspurger MixedPoints
universe u v

namespace HNTRuns

/-- The successive orders prescribed by the unmatched endings on a single line. -/
def Orders (k : ℕ) : ℕ → Multisegment → ℤ → Prop
  | 0, _, _ => True
  | l+1, a, y => (unmatched a y).card = k ∧ Orders k l (leftDerivative a y) (y+1)

/-- A string of highest left derivatives of order `k` starting at `x+y`
with consecutive coordinates, on GL Langlands heads. -/
def Run {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (T : F.TopologicalData)
    (ρ : T.CuspidalDatum.{max u v,u}) (x : ℝ) (k : ℕ) : ℕ → Multisegment → ℤ → Prop
  | 0, _, _ => True
  | l+1, a, y => ∃ a', Highest.{u,v} F T ρ x a y k a' ∧ Run F T ρ x k l a' (y+1)
end HNTRuns
open HNTRuns

/-- Transport an old string strictly before the new points, or start at the first
new point and remove pairs through a range of vanishing old derivatives. -/
def HNTRunsStatement : Prop :=
  MixedPointsStatement.{u,v} →
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (T : F.TopologicalData)
    (ρ : T.CuspidalDatum.{max u v,u}) (x : ℝ) (a : Multisegment) (c : ℤ) (r : ℕ),
    (∀ (k l : ℕ) (y : ℤ), y + (l : ℤ) ≤ c → Orders k l a y →
      Run.{u,v} F T ρ x k l (a + doubled c r) y) ∧
    (∀ l ≤ r, (∀ y : ℤ, y < c + (l : ℤ) → unmatched a y = 0) →
      Run.{u,v} F T ρ x 2 l (a + doubled c r) c)

end Langlands.Endoscopy.CoTempered
