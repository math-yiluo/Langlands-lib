import Langlands.Stabilization.Local.WeightedReal.RealUnipotentJacobian
import Langlands.GroupScheme.Unipotent.SchemeUnitriangular

/-! # Principal open sets in a real unipotent group -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.GroupScheme Langlands.Endoscopy
open scoped CategoryTheory.MonObj SimultaneousTransfer.PointInstances Transfer.Archimedean

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- A principal open with a real point in a unipotent group has full Haar measure. -/
def RealUnipotentGenericStatement
    {U : GroupScheme (Spec (CommRingCat.of ℝ))} [IsAffineHom U.X.hom]
    [IsAffine U.X.left] [LocallyOfFiniteType U.X.hom]
    (du : Measure (rationalPoints U)) [du.IsHaarMeasure]
    (f : AffineCoordinates.algebra U) : Prop :=
  let h := fun u => Unipotent.affinePointHom U (CommAlgCat.of (CommRingCat.of ℝ) ℝ)
    (U.rationalPointsAffineHomeomorph u) f
  IsUnipotent U → (∃ u, h u ≠ 0) → ∀ᵐ u ∂du, h u ≠ 0

#check RealUnipotentGenericStatement

end Langlands.Stabilization.Local.WeightedReal
