import Langlands.MathlibBase
import Langlands.AbelianVariety.FiniteField.HondaTateStatement

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory

namespace Langlands.AbelianVariety

/-- **Weil's theorem** (Mumford, *Abelian Varieties*, 2nd ed., §21, printed
pp. 203–206, from the positivity of the Rosati involution, printed p. 192). For an abelian
variety `A` over a finite field `k`, every complex root of the minimal polynomial over `ℚ`
of the Frobenius endomorphism of `A` in `End⁰(A)` is an algebraic integer all of whose
conjugates have absolute value `|k|^{1/2}`. -/
def AbelianVarietyFrobeniusWeilStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety A]
    (z : ℂ), Polynomial.aeval z (minpoly ℚ (frobenius0 A)) = 0 → IsWeilQNumber (Nat.card k) z

end Langlands.AbelianVariety
