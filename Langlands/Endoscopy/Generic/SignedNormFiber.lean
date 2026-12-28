import Langlands.Group.GL.Basic
import Langlands.Endoscopy.Generic.UnitExponentialAlgebra
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-! # Exponential transporters and characteristic polynomials of twisted norms -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open NormedSpace

/-- For fixed unit exponentials, norm transporters coincide with Lie
transporters. Twisted transporters are precisely the fixed ones. On a
regular fiber, the norm and Lie characteristic polynomials determine one
another at the given scale. -/
def SignedNormFiberStatement : Prop :=
  ∀ {E : Type} [NontriviallyNormedField E] [IsUltrametricDist E] [CharZero E]
    [ProperSpace E] [CompleteSpace E] (n : ℕ) (θ : MulAut (GeneralLinear n E)),
    Function.Involutive θ → ∀ (c : Eˣ) (X Y : Matrix (Fin n) (Fin n) E)
      (g h : GeneralLinear n E), θ g = g → θ h = h →
      g.val = exp (c • X) → h.val = exp (c • Y) →
      (∀ p : GeneralLinear n E,
        let L := (p⁻¹).val * X * p.val = Y
        (p⁻¹ * g ^ 2 * p = h ^ 2 ↔ L) ∧ (p⁻¹ * g * θ p = h ↔ θ p = p ∧ L)) ∧
      ((g ^ 2).val.charpoly.Separable ↔ X.charpoly.Separable) ∧
      (X.charpoly.Separable → ((g ^ 2).val.charpoly = (h ^ 2).val.charpoly ↔
        X.charpoly = Y.charpoly))

end Langlands.Endoscopy.Generic
