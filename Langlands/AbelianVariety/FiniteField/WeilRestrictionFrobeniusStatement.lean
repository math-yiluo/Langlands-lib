import Langlands.AbelianVariety.FiniteField.Frobenius
import Mathlib.FieldTheory.Minpoly.Basic

open AlgebraicGeometry CategoryTheory

namespace Langlands.AbelianVariety

/-- The minimal polynomial substitution arising from Weil restriction along a finite
field extension, including the trivial abelian variety. -/
def WeilRestrictionFrobeniusStatement : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Finite k] [Finite K] [Algebra k K]
    (B : Over (Spec (.of K))) [GrpObj B] [IsAbelianVariety B],
    ∃ (A : Over (Spec (.of k))) (_ : GrpObj A) (_ : IsAbelianVariety A),
      minpoly ℚ (frobenius0 A) =
        (minpoly ℚ (frobenius0 B)).comp (Polynomial.X ^ Module.finrank k K)

end Langlands.AbelianVariety
