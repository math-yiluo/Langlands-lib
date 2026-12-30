import Langlands.Endoscopy.LieTrace.WeightedOrbital
import Langlands.GroupScheme.Lie.KernelTargetMaps

/-! # Displacement measure in a rational Levi chart -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LieKernel MeasureTheory SimultaneousTransfer
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances ENNReal
universe u

namespace LieParabolic
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G L : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine L.X.left] [LocallyOfFiniteType L.X.hom]
  (C : LeviCoordinates (Iso.refl G) (Iso.refl L))

/-- Inclusion of the Lie algebra of the Levi. -/
def incl : Space L →ₗ[F] Space G :=
  Lie.targetMapLinear (C.levi ≫ C.incl) F

/-- Lie algebra of the supplied radical, as a subspace of the ambient algebra. -/
def radical : Submodule F (Space G) :=
  LinearMap.range (Lie.targetMapLinear (C.radical ≫ C.incl) F)

/-- Inclusion of the two parabolic coordinates by addition. -/
def sumMap : Space L × radical C →ₗ[F] Space G :=
  (incl C).coprod (radical C).subtype

/-- Inverse adjoint displacement of a Levi vector by the radical. -/
def shift (z : Space L) (u : C.chart.U) : Space G :=
  u.val⁻¹ • incl C z - incl C z

/-- The normalization of the Lie radical measure relative to the chart Haar
measure, expressed by the pushforward for all ambient regular Levi points. -/
def Matches (dN : Measure (radical C)) : Prop :=
  ∀ z : Space L, Regular G (incl C z) → ∀ l : rationalPoints L,
    C.chart.du.map (shift C (l⁻¹ • z)) =
      ENNReal.ofReal (lieDiscriminantFactor F z / lieDiscriminantFactor F (incl C z)) •
        dN.map (radical C).subtype

end LieParabolic
open LieParabolic

/-- The Lie parabolic coordinates form a closed embedding. One additive Haar
measure on the radical gives the displacement formula for all regular points. -/
def ParabolicDisplacementStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G L : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine L.X.left] [LocallyOfFiniteType L.X.hom]
    (C : LeviCoordinates (Iso.refl G) (Iso.refl L)),
    _root_.Topology.IsClosedEmbedding (sumMap C) ∧
      ∃ dN : Measure (radical C), dN.IsAddHaarMeasure ∧ Matches C dN

end Langlands.Endoscopy.LieTrace
