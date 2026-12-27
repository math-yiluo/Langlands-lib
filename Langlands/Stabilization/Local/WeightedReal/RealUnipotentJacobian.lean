import Langlands.Endoscopy.Transfer.Archimedean
import Langlands.GroupScheme.Unipotent.ExponentialCoordinates

/-! # Real unipotent change of variables in twisted parabolic induction -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.GroupScheme Langlands.Endoscopy
open scoped CategoryTheory.MonObj SimultaneousTransfer.PointInstances Transfer.Archimedean NNReal

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- Haar images under an automorphism and its twisted commutator on a real
unipotent group. The commutator requires the absence of fixed Lie vectors. -/
def RealUnipotentJacobianStatement
    {U : GroupScheme (Spec (CommRingCat.of ℝ))} [IsAffineHom U.X.hom]
    [IsAffine U.X.left] [LocallyOfFiniteType U.X.hom]
    (α : U ≅ U) (du : Measure (rationalPoints U)) [du.IsHaarMeasure] : Prop :=
  let A := Lie.targetMapLinear α.hom ℝ
  let a := rationalPoints.map α.hom
  let f := fun n => (a n)⁻¹ * n
  IsUnipotent U →
  A.det ≠ 0 ∧ du.map a = (Real.toNNReal |A.det⁻¹|) • du ∧
    ((LinearMap.id - A).det ≠ 0 → Function.Bijective f ∧
      du.map f = (Real.toNNReal |(LinearMap.id - A).det⁻¹|) • du)

#check RealUnipotentJacobianStatement

end Langlands.Stabilization.Local.WeightedReal
