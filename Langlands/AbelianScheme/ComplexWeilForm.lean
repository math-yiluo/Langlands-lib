import Langlands.AbelianScheme.ComplexPolarizationRiemannStatement
import Langlands.AbelianScheme.PolarizedFiniteLevel.Data

/-! # Integral forms computing the finite Weil values of a homomorphism to the dual -/

noncomputable section

open AlgebraicGeometry CategoryTheory

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.AbelianScheme

open PolarizedFiniteLevel

/-- An integral bilinear form `E` on the period lattice computes the finite Weil
values of a homomorphism `lam` to the actual dual with the exponent sign `ε`:
for every positive `n` and periods `x, y`, the Weil pairing of the `n`-torsion
points `exp(x / n)` and `lam (exp(y / n))` equals `exp(2 π i ε / n) ^ E(x, y)`. -/
def IsComplexWeilForm (P : Prerequisites.{0}) {A : AbelianScheme ComplexBase}
    (u : ComplexExponential A) (W : DualWitness A) (ε : ℤ) (lam : A ⟶ W.dual P)
    (E : LinearMap.BilinForm ℤ u.periodLattice) : Prop :=
  ∀ (n : ℕ) (hn : 0 < n) (x y : u.periodLattice),
    complexPolarizationWeilValue P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability A u W.hasDual W.geometry
      W.inverseBundle W.evaluation lam n hn x y =
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (ε : ℂ) / n) ^ E x y

end Langlands.AbelianScheme
