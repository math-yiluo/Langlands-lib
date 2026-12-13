import Langlands.AbelianVariety.FiniteField.HondaTateStatement

open AlgebraicGeometry CategoryTheory

namespace Langlands.AbelianVariety

/-- Each complex root of the minimal polynomial of Frobenius occurs up to
conjugacy on a simple abelian variety over the same field. -/
def SimpleFrobeniusFactorStatement : Prop :=
  ∀ (k : Type) [Field k] [Finite k]
    (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety A] (α : ℂ),
    Polynomial.aeval α (minpoly ℚ (frobenius0 A)) = 0 →
      ∃ (B : Over (Spec (.of k))) (_ : GrpObj B) (_ : IsAbelianVariety B),
        IsSimple B ∧ minpoly ℚ (frobenius0 B) = minpoly ℚ α

end Langlands.AbelianVariety
