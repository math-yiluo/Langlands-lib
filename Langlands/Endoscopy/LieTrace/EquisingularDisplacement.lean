import Langlands.Endoscopy.LieTrace.OrbitalRadical
import Langlands.Endoscopy.LieTrace.ParabolicDisplacement

/-! # Displacement in a parabolic with an equisingular Levi element -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LieKernel MeasureTheory SimultaneousTransfer LieAlgebra
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances ENNReal
universe u

/-- The nonnegative real half-discriminant on the quotient by the generalized kernel. -/
def orbitalAbsFactor (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {V : Type*} [LieRing V] [LieAlgebra F V] (x : V) : ℝ :=
  Real.sqrt (LocalField.residueNormalizedAbsoluteValue F (orbitalDiscriminant F x))

namespace LieParabolic
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G L : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine L.X.left] [LocallyOfFiniteType L.X.hom]
  (C : LeviCoordinates (Iso.refl G) (Iso.refl L))

/-- The Lie centralizer in the ambient algebra is contained in the Levi algebra. -/
def LieCentralizerInLevi (z : Space L) : Prop :=
  LinearMap.ker (ad F _ (incl C z)) ≤ LinearMap.range (incl C)

/-- The displacement measure for all Levi elements with the Lie centralizer inclusion. -/
def EquisingularMatches (dN : Measure (radical C)) : Prop :=
  ∀ z : Space L, LieCentralizerInLevi C z → ∀ l : rationalPoints L,
    C.chart.du.map (shift C (l⁻¹ • z)) =
      ENNReal.ofReal (orbitalAbsFactor F z / orbitalAbsFactor F (incl C z)) •
        dN.map (radical C).subtype

end LieParabolic
open LieParabolic

/-- A common additive Haar measure on the radical for equisingular displacement. -/
def EquisingularDisplacementStatement : Prop :=
  OrbitalDiscriminantStatement.{u,u} → OrbitalRadicalStatement.{u} →
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G L : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine L.X.left] [LocallyOfFiniteType L.X.hom]
    (C : LeviCoordinates (Iso.refl G) (Iso.refl L)), Pairing G →
    ∃ dN : Measure (radical C), dN.IsAddHaarMeasure ∧ EquisingularMatches C dN

end Langlands.Endoscopy.LieTrace
