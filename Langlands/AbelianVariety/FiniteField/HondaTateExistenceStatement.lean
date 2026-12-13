import Langlands.AbelianVariety.FiniteField.HondaTateStatement

open AlgebraicGeometry CategoryTheory

namespace Langlands.AbelianVariety

/-- Every integral Weil number of weight one occurs up to conjugacy as the
Frobenius of a simple abelian variety over the given finite field. -/
def HondaTateExistenceStatement : Prop :=
  ∀ (k : Type) [Field k] [Finite k],
    ∀ α : ℂ, IsWeilQNumber (Nat.card k) α →
      ∃ (A : Over (Spec (.of k))) (_ : GrpObj A) (_ : IsAbelianVariety A),
        IsSimple A ∧ minpoly ℚ (frobenius0 A) = minpoly ℚ α

end Langlands.AbelianVariety
