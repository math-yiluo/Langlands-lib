import Langlands.Endoscopy.LieTrace.EquisingularDisplacement
import Langlands.GroupScheme.Lie.CocharacterGrading

/-! # Equisingular shifts in the split centre of a Levi -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LieKernel SimultaneousTransfer LieParabolic LieAlgebra Filter
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
universe u

/-- The span of the differentials of the rational central cocharacters. -/
def splitCenterLie {F : Type u} [Field F] (M : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom M.X.hom] : Submodule F (Space M) :=
  Submodule.span F {d | ∃ χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ M,
    IsCentral χ ∧ Lie.cocharacterLieVector χ = d}

/-- Generic shifts preserve the Levi centralizer and introduce no additional
ambient centralizers, both on rational points and in the Lie algebra. -/
def GenericLieShiftStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    [IsAffineHom M.X.hom] [LocallyOfFiniteType M.X.hom]
    (C : LeviCoordinates (Iso.refl G) (Iso.refl M)),
    (∀ z : splitCenterLie M, (∀ m : rationalPoints M, m • z.val = z.val) ∧
      ∀ X : Space M, ⁅z.val, X⁆ = 0) ∧
    ∃ d : splitCenterLie M, ∀ X : Space M,
      ∃ U : Set (splitCenterLie M), IsOpen U ∧ Dense U ∧
        (∀ z : splitCenterLie M, ∀ᶠ t : F in cofinite, z + t • d ∈ U) ∧
        ∀ z ∈ U, torus G (incl C (X + z.val)) = (torus M X).map C.chart.i ∧
          LinearMap.ker (ad F _ (incl C (X + z.val))) =
            (LinearMap.ker (ad F _ X)).map (incl C)

end Langlands.Endoscopy.LieTrace
