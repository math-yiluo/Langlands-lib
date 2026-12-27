import Langlands.Stabilization.Local.WeightedReal.Equisingular

/-! # Change of variables on the radical of a real twisted parabolic -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.GroupScheme Langlands.Endoscopy SimultaneousTransfer
open scoped CategoryTheory.MonObj SimultaneousTransfer.PointInstances Transfer.Archimedean NNReal

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- The radical image identity with one scalar for the entire twisted Levi orbit. -/
def RealRadicalChangeStatement
    {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G} {τ : M ≅ M}
    {D : LeviChart θ τ} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (P : RealParabolic D) [IsAffineHom P.U.X.hom] [IsAffine P.U.X.left]
    [LocallyOfFiniteType P.U.X.hom] (y : rationalPoints M)
    (du : Measure (rationalPoints P.U)) [du.IsHaarMeasure] : Prop :=
  let i := rationalPoints.map (P.radical ≫ P.incl)
  let j := rationalPoints.map D.j
  let b := (Lie.targetMapLinear P.action.hom ℝ).det
  ∃ α : P.U ≅ P.U,
    α.hom ≫ P.radical ≫ P.incl = (P.radical ≫ P.incl) ≫ (adjointAt θ (D.point y)).hom ∧
    b ≠ 0 ∧
    let d := (LinearMap.id - Lie.targetMapLinear α.inv ℝ).det
    d ≠ 0 → ∀ x : rationalPoints M,
      let v := (rationalTwist τ).conj x y
      du.map (fun n => (rationalTwist θ).conj (i n) (D.point v)) =
        (Real.toNNReal |d⁻¹| * Real.toNNReal |b⁻¹|) •
          du.map (fun n => j v * i n * D.z)

#check RealRadicalChangeStatement

end Langlands.Stabilization.Local.WeightedReal
