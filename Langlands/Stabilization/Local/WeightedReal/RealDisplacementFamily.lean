import Langlands.Endoscopy.Transfer.Archimedean
import Langlands.GroupScheme.Unipotent.ExponentialCoordinates

/-! # Continuous inversion for families on a real unipotent group -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.Endoscopy
open scoped CategoryTheory.MonObj SimultaneousTransfer.PointInstances Transfer.Archimedean

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- In a continuous family of algebraic automorphisms of a real unipotent group
with invertible Lie displacement, the inverse of the twisted commutator varies
continuously with the parameter and the target. -/
def RealDisplacementFamilyStatement
    {U : GroupScheme (Spec (CommRingCat.of ℝ))} [IsAffineHom U.X.hom]
    [IsAffine U.X.left] [LocallyOfFiniteType U.X.hom]
    {X : Type} [TopologicalSpace X] (α : X → (U ≅ U)) : Prop :=
  let a := fun t => rationalPoints.map (α t).hom
  IsUnipotent U →
  Continuous (fun z : X × rationalPoints U => a z.1 z.2) →
  (∀ t, (LinearMap.id - Lie.targetMapLinear (α t).hom ℝ).det ≠ 0) →
  ∃ N : X × rationalPoints U → rationalPoints U, Continuous N ∧
    ∀ t u n, (a t n)⁻¹ * n = u ↔ n = N (t,u)

#check RealDisplacementFamilyStatement

end Langlands.Stabilization.Local.WeightedReal
