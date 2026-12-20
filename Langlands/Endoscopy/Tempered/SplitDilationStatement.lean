import Langlands.Endoscopy.Tempered.SplitCentralizerStatement

noncomputable section
namespace Langlands.Endoscopy.SplitBC
universe u

/-- Conjugation realizing square dilation on the nilpotent orbit, with its
determinant on the stabilizer Lie algebra. -/
def SplitDilationStatement : Prop :=
  ∀ (F : Type u) [Field F] [CharZero F] (b : Family) (n : ℕ) (c : Fin n → F),
    (∀ i, c i ≠ 0) →
    let Y := ∑ i : Fin n, c i • negativeSimple b F i
    ∀ t : Fˣ, ∃ g : points b n F, g ∈ torus b n F ∧
      g.val.val * Y * (g.val⁻¹).val = (t.val ^ 2) • Y ∧
      ∃ e : lieCentralizer Y ≃ₗ[F] lieCentralizer Y,
        (∀ M : lieCentralizer Y, (e M).val = g.val.val * M.val * (g.val⁻¹).val) ∧
        LinearEquiv.det e = t ^ (2 * n ^ 2)

end Langlands.Endoscopy.SplitBC
