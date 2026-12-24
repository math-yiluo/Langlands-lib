import Langlands.Stabilization.Geometric.GeometricLocalization

/-! # Generalized Weyl polynomials across the components of a K-group -/

noncomputable section

open Langlands.Global

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric

/-- Geometric conjugacy for a multiple group preserves the shifted adjoint
characteristic polynomial. Consequently the Weyl tuple is constant on all
orbits over a fixed stable semisimple part. -/
def WeylConstancyStatement : Prop :=
  (∀ (k : Type u) [Field k] [CharZero k] (M : MultipleGroup k) (i j : M.Index)
    (x : (M.component i).points) (y : (M.component j).points),
    M.GeometricallyConjugate (i := i) (j := j) x y →
    weylPolynomial (M.component i).reductive x = weylPolynomial (M.component j).reductive y) ∧
  ∀ (F : Type u) [Field F] [NumberField F] (G : GlobalKGroup F)
    (Z : GlobalCentralTorus G) (ζ : Z.Character) (S : Finset (Place F)), ζ.WeylConstant S

end Langlands.Stabilization.Geometric
