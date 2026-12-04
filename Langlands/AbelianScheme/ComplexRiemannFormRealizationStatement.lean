import Langlands.AbelianScheme.ComplexWeilForm
import Langlands.AbelianScheme.PolarizedFiniteLevel.CubicPolarizationLocus.MumfordLaws

/-! # Every positive Riemann form on the periods comes from an ample line bundle -/

noncomputable section

open AlgebraicGeometry CategoryTheory

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry.Picard PolarizedFiniteLevel

/-- Every positive Riemann form on the period lattice of a complex abelian scheme
computes, with one of the two signs `± 1`, the finite Weil values of the Mumford
homomorphism of some ample line bundle. -/
def ComplexRiemannFormRealizationStatement : Prop :=
  ∀ (P : Prerequisites.{0}) (A : AbelianScheme ComplexBase) (u : ComplexExponential A)
    (W : DualWitness A) (R : ComplexRiemannForm u.periodLattice),
    ∃ L : LineBundle A.X.left, L.IsAmple ∧
      (IsComplexWeilForm P u W 1 (lineBundleMumford P A W L) R.integralForm ∨
        IsComplexWeilForm P u W (-1) (lineBundleMumford P A W L) R.integralForm)

end Langlands.AbelianScheme
