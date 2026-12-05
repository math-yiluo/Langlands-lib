import Langlands.AbelianScheme.ComplexAppellHumbertStatement

/-! # Positive Appell–Humbert forms have multiples carried by ample line bundles -/

noncomputable section

open AlgebraicGeometry CategoryTheory

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry.Picard

/-- Every integral alternating form `E` on the period lattice of a complex abelian
scheme whose Hermitian form is positive definite, `E(i x, x) > 0` for `x ≠ 0`, has a
positive multiple `N E` that is the Appell–Humbert form of an ample line bundle: the
line bundle has a trivialization along the actual exponential presenting it as
`L(N H, α)` for some unitary `α`. -/
def ComplexAppellHumbertPositiveMultipleStatement : Prop :=
  ∀ (A : AbelianScheme ComplexBase) (u : ComplexExponential A)
    (F : ComplexIntegralAlternatingForm u.periodLattice),
    (∀ x : Fin u.dimension → ℂ, x ≠ 0 → 0 < F.realForm (Complex.I • x) x) →
      ∃ N : ℕ, 0 < N ∧ ∃ L : LineBundle A.X.left, L.IsAmple ∧
        ∃ (F' : ComplexIntegralAlternatingForm u.periodLattice) (α : u.periodLattice → ℂ)
          (c : ExponentialCoordinate u L), c.IsAppellHumbert F' α ∧
            F'.integralForm = N • F.integralForm

end Langlands.AbelianScheme
