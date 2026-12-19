import Langlands.Endoscopy.SimultaneousTransfer.Source
import Langlands.Endoscopy.SimultaneousTransfer.ParabolicIntegral
import Langlands.GroupScheme.Rational.LeviSubgroup

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal
namespace Langlands.Endoscopy.SimultaneousTransfer

open Langlands.GroupScheme
open scoped PointInstances

universe u
variable {F : Type u} [Field F] {G M : GroupScheme (Spec (CommRingCat.of F))}
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]

/-- A rational twisted Levi in a parabolic, with the radical and the associated
coordinates on rational points. The Levi origin maps to `z` in the ambient chart. -/
structure LeviCoordinates (α : G ≅ G) (β : M ≅ M) where
  reductive : IsConnectedReductive G
  finiteOrder : FiniteGeometricOuterOrder α
  leviOrder : FiniteGeometricOuterOrder β
  P : GroupScheme (Spec (CommRingCat.of F))
  U : GroupScheme (Spec (CommRingCat.of F))
  [affineU : IsAffineHom U.X.hom]
  [finiteU : LocallyOfFiniteType U.X.hom]
  incl : P ⟶ G
  levi : M ⟶ P
  radical : U ⟶ P
  parabolic : IsParabolicSubgroup incl
  rational : IsRationalLeviSubgroup levi
  unipotent : LeviSubgroup.IsGeometricUnipotentRadical radical
  decomposition : IsIso (subgroupMultiplication levi radical)
  z : rationalPoints G
  twist : β.hom ≫ levi ≫ incl = (levi ≫ incl) ≫ (adjointAt α z).hom
  chart : ParabolicChart (rationalTwist α) (rationalTwist β)
  points : ∀ m, chart.i m = rationalPoints.map (levi ≫ incl) m
  origin : ∀ m, chart.j m = chart.i m * z
  range : chart.U = (rationalPoints.map (radical ≫ incl)).range
  action : rationalPoints M → (U ≅ U)
  square : ∀ m, (action m).hom ≫ radical ≫ incl =
    (radical ≫ incl) ≫ (adjointAt α (chart.j m)).hom

attribute [instance] LeviCoordinates.affineU LeviCoordinates.finiteU

namespace LeviCoordinates
variable {α : G ≅ G} {β : M ≅ M} (L : LeviCoordinates α β)

/-- Points strongly regular both in the Levi and in the ambient space. -/
def regular : Set (Regular β) := {p | Nonempty (RegularModel α (L.chart.j p.val))}

def ambient (p : L.regular) : Regular α := ⟨L.chart.j p.val.val, p.property⟩

/-- The Lie comparison also applies to projections from a central extension,
where one may only know the torus condition on the neutral centralizers. -/
def Toral (y : rationalPoints M) : Prop :=
  (∃ m : SemisimpleModel β y, IsTorus (identityComponent m.Z)) ∧
  ∃ g : SemisimpleModel α (L.chart.j y), IsTorus (identityComponent g.Z)

/-- Absolute determinant of `1 - Ad(y)⁻¹` on the full radical Lie algebra. -/
def jac (y : rationalPoints M) : ℝ≥0 :=
  Real.toNNReal (LocalField.residueNormalizedAbsoluteValue F
    (LinearMap.det (LinearMap.id - Lie.targetMapLinear (L.action y).inv F)))

/-- Absolute determinant of `Ad(y)` on the radical Lie algebra. -/
def modulus (y : rationalPoints M) : ℝ≥0 :=
  Real.toNNReal (LocalField.residueNormalizedAbsoluteValue F
    (LinearMap.det (Lie.targetMapLinear (L.action y).hom F)))

end LeviCoordinates

/-- Haar change of variables for the twisted unipotent commutator and the
Levi modulus, in local characteristic zero. -/
def LeviJacobianStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (G M : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [IsAffine M.X.left] [LocallyOfFiniteType G.X.hom]
    [LocallyOfFiniteType M.X.hom] (α : G ≅ G) (β : M ≅ M) (L : LeviCoordinates α β),
    (∀ y, L.chart.root y ^ 2 = L.modulus y) ∧
    ∀ y, L.Toral y → L.chart.Jacobian y (L.jac y)

/-- The full radical determinant accounts for the change in moving discriminants. -/
def LeviDiscriminantStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (G M : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [IsAffine M.X.left] [LocallyOfFiniteType G.X.hom]
    [LocallyOfFiniteType M.X.hom] [IsAffineHom G.X.hom] [IsAffineHom M.X.hom]
    (α : G ≅ G) (β : M ≅ M) (L : LeviCoordinates α β) (y : rationalPoints M),
    L.Toral y → sqrtDiscriminant α (L.chart.j y) = sqrtDiscriminant β y *
      (Real.sqrt (L.modulus y : ℝ) : ℂ) * (L.jac y : ℂ)

end Langlands.Endoscopy.SimultaneousTransfer
