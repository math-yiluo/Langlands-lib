import Langlands.TraceFormula.Local.EquisingularJ

/-! # The relative determinant at an equisingular twisted Levi point -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy.SimultaneousTransfer TraceFormula.Local
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe u

/-- The determinant on the moving quotient factors when the connected
centralizer lies in the Levi. The Levi may have a nontoral centralizer. -/
def EquisingularFactorLaws : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (G M : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [IsAffine M.X.left] [LocallyOfFiniteType G.X.hom]
    [LocallyOfFiniteType M.X.hom] [IsAffineHom G.X.hom] [IsAffineHom M.X.hom]
    (α : G ≅ G) (β : M ≅ M) (L : LeviCoordinates α β) (y : rationalPoints M)
    (C : PointCentralizer α (L.chart.j y)),
    (∃ j : identityComponent C.Z ⟶ M, j ≫ L.levi ≫ L.incl = identityComponentι C.Z ≫ C.i) →
    Function.Injective (LinearMap.id - Lie.targetMapLinear (L.action y).hom F :
      Module.End F (Additive (lieKernel L.U F))) ∧
    0 < L.modulus y ∧ 0 < L.jac y ∧
    sqrtDiscriminant α (L.chart.j y) = sqrtDiscriminant β y *
      (Real.sqrt (L.modulus y : ℝ) : ℂ) * (L.jac y : ℂ)

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.EquisingularFactorLaws
