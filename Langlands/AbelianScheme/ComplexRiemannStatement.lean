import Langlands.AbelianScheme.ComplexPeriodTorsion
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-! # Riemann's algebraization and full faithfulness for complex tori -/

noncomputable section

open CategoryTheory

set_option autoImplicit false

namespace Langlands.AbelianScheme

/-- An integral Riemann form on the lattice, with its real extension. The
positive convention is `B(x, i x) > 0` away from zero. -/
structure ComplexRiemannForm {d : ℕ} (Λ : Submodule ℤ (Fin d → ℂ)) where
  integralForm : LinearMap.BilinForm ℤ Λ
  realForm : LinearMap.BilinForm ℝ (Fin d → ℂ)
  integral_agreement (v w : Λ) :
    realForm (v : Fin d → ℂ) (w : Fin d → ℂ) = (integralForm v w : ℝ)
  alternating : realForm.IsAlt
  complex_invariant (x y : Fin d → ℂ) :
    realForm (Complex.I • x) (Complex.I • y) = realForm x y
  positive (x : Fin d → ℂ) (hx : x ≠ 0) : 0 < realForm x (Complex.I • x)

/-- A complex torus with a Riemann form is algebraized by an actual abelian
scheme. The complex linear map of covering spaces identifies its lattice
with the period lattice of the chosen exponential. -/
def ComplexTorusAlgebraizationStatement : Prop :=
  ∀ (u : ComplexExponentialSystem) (d : ℕ) (Λ : Submodule ℤ (Fin d → ℂ))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ], ComplexRiemannForm Λ →
    ∃ (A : AbelianScheme ComplexBase) (e : (Fin d → ℂ) ≃ₗ[ℂ] (Fin (u.obj A).dimension → ℂ)),
      Λ.map (e.toLinearMap.restrictScalars ℤ) = (u.obj A).periodLattice

/-- Every complex linear homomorphism of the two Lie spaces that preserves
the actual period lattices comes from a unique algebraic homomorphism. -/
def ComplexTorusFullFaithfulnessStatement : Prop :=
  ∀ (u : ComplexExponentialSystem) (A B : AbelianScheme ComplexBase)
    (f : (Fin (u.obj A).dimension → ℂ) →ₗ[ℂ] (Fin (u.obj B).dimension → ℂ)),
    (∀ x ∈ (u.obj A).periodLattice, f x ∈ (u.obj B).periodLattice) →
      ∃! g : A ⟶ B, u.coordinateDifferential g = f

/-- The projectivity and algebraic homomorphism parts of Riemann's theorem,
using the actual complex exponential and Lie functor. -/
def ComplexRiemannStatement : Prop :=
  ComplexTorusAlgebraizationStatement ∧ ComplexTorusFullFaithfulnessStatement

end Langlands.AbelianScheme
