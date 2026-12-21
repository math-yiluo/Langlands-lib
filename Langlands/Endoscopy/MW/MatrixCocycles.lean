import Langlands.Group.FormSelfAdjointMean
import Langlands.Group.InternalPolarFactors

/-! # Finiteness of real cocycle classes for self-adjoint matrix groups -/

open Matrix Langlands.Group.AlgebraicMatrixPowers Langlands.Group.FormSelfAdjointMean

namespace Langlands.Endoscopy.MW

/-- A closed polynomial matrix group stable by adjoints and entrywise conjugation
has finitely many representatives for its real cocycle classes. -/
def MatrixCocyclesFiniteStatement : Prop :=
  ∀ (n : ℕ) (H : Subgroup (GL (Fin n) ℂ)),
    IsClosed (H : Set (GL (Fin n) ℂ)) → IsPolynomiallyDefined H →
    (∀ g ∈ H, star g ∈ H) → (∀ g ∈ H, conjGL g ∈ H) →
    ∃ S : Set (GL (Fin n) ℂ), S.Finite ∧ (∀ x ∈ S, x ∈ H ∧ conjGL x = x⁻¹) ∧
      ∀ g ∈ H, conjGL g = g⁻¹ → ∃ b ∈ H, b * g * (conjGL b)⁻¹ ∈ S

end Langlands.Endoscopy.MW
