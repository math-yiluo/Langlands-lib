import Langlands.Stabilization.Local.WeightedReal.RealRegularFamily
import Langlands.GroupScheme.Unipotent.ExponentialCoordinates

/-! # Inversion of unipotent displacement over a function algebra -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- The displacement equation on a real unipotent group can be solved in the
parameter algebra whenever it contains the coefficients of the differential,
the reciprocal of the linear displacement determinant and the target coordinates. -/
def RealPolynomialDisplacementStatement
    {U : GroupScheme (Spec (CommRingCat.of ℝ))} [IsAffineHom U.X.hom]
    [IsAffine U.X.left] [LocallyOfFiniteType U.X.hom]
    {X : Type*} (S : Subalgebra ℝ (X → ℝ)) (α : X → (U ≅ U))
    (z : X → rationalPoints U) : Prop :=
  let A := fun x => Lie.targetMapLinear (α x).hom ℝ
  IsUnipotent U →
  (∀ (v : Additive (lieKernel U ℝ)) (f : Additive (lieKernel U ℝ) →ₗ[ℝ] ℝ),
    (fun x => f (A x v)) ∈ S) →
  (∃ q ∈ S, ∀ x, q x * (LinearMap.id - A x).det = 1) →
  RegularIn S z →
  ∃ g : X → rationalPoints U, RegularIn S g ∧
    ∀ x w, (rationalPoints.map (α x).hom w)⁻¹ * w = z x ↔ w = g x

#check RealPolynomialDisplacementStatement

end Langlands.Stabilization.Local.WeightedReal
