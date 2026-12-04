import Langlands.AbelianScheme.ComplexPeriodTorsion

/-! # Algebraicity of holomorphic homomorphisms of complex abelian schemes -/

noncomputable section

open CategoryTheory AlgebraicGeometry

set_option autoImplicit false

namespace Langlands.AbelianScheme

/-- For complex exponentials of two abelian schemes over `Spec ℂ`, every complex linear
map of the covering spaces carrying periods to periods is induced on complex points by
an algebraic homomorphism. -/
def ComplexHomAlgebraicityStatement : Prop :=
  ∀ (A B : AbelianScheme ComplexBase) (EA : ComplexExponential A) (EB : ComplexExponential B)
    (f : (Fin EA.dimension → ℂ) →ₗ[ℂ] (Fin EB.dimension → ℂ)),
    (∀ x ∈ EA.periodLattice, f x ∈ EB.periodLattice) →
      ∃ g : A ⟶ B, ∀ x, complexPointMap g (EA.exp x) = EB.exp (f x)

end Langlands.AbelianScheme
