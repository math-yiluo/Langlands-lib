import Langlands.AbelianScheme.ComplexWeilForm
import Langlands.AbelianScheme.PolarizedFiniteLevel.CubicPolarizationLocus.MumfordLaws

/-! # The finite Weil values of an ample line bundle on a complex abelian scheme -/

noncomputable section

open AlgebraicGeometry CategoryTheory

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry.Picard PolarizedFiniteLevel

/-- There is one sign `σ = ± 1` such that, for every complex abelian scheme with
its actual exponential and dual presentation, the Mumford homomorphism of every
ample line bundle has its finite Weil values computed, with the sign `σ`, by the
integral form of a positive Riemann form on the period lattice. -/
def ComplexAmpleWeilFormStatement : Prop :=
  ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧
    ∀ (P : Prerequisites.{0}) (A : AbelianScheme ComplexBase) (u : ComplexExponential A)
      (W : DualWitness A) (L : LineBundle A.X.left), L.IsAmple →
      ∃ R : ComplexRiemannForm u.periodLattice,
        IsComplexWeilForm P u W σ (lineBundleMumford P A W L) R.integralForm

end Langlands.AbelianScheme
