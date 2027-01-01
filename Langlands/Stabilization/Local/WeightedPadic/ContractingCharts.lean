import Langlands.Stabilization.Local.WeightedPadic.JacquetConstituents
import Langlands.Representation.Exponents.ContractingCocharacterUnitaryExponent

/-! # Inverse contracting points on two charts of the same Levi -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic.TraceImage.Separation
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarmonicAnalysis
open Aubert.General Aubert.General.RepresentedParabolic
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {M N : SourceSpace F}

/-- A point of the split component on a cocharacter defining the chart radical. -/
def ContractingPoint (Q : SourceLevi M N) (z : Subgroup.center (rationalPoints N.G)) : Prop :=
  ∃ (A : CommGroupScheme (Spec (CommRingCat.of F))) (a : A.toGrp ⟶ N.G)
    (c : cocharacterLattice A) (x : Fˣ), IsSplitComponent a ∧
    SubgroupFunctor.range (Q.L.radical ≫ Q.L.incl) =
      Dynamic.unipotent (CommGroupScheme.groupHom c ≫ a ≫ Q.L.levi ≫ Q.L.incl) ∧
    (Plancherel.fieldOrderUnits F x).toAdd = 1 ∧
    z.val = rationalPoints.map a (CocharacterUniformizer.cocharacterPoints F A c x)

/-- A pair of charts with inverse contracting points and fixed twisting origin. -/
def ContractingCharts : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {M N : SourceSpace F},
    AdmissibleCharacter M → AdmissibleCharacter N → ∀ (Q : SourceLevi M N),
    Lie.dimension N.G < Lie.dimension M.G →
    ∃ (R : SourceLevi M N) (z : Subgroup.center (rationalPoints N.G)),
      SameLevi Q R ∧ ContractingPoint Q z ∧ ContractingPoint R z⁻¹

/-- The geometric choice suffices for the two ordinary spectral bounds. -/
def ContractingReduction : Prop := ContractingCharts → OrdinaryExponents.{u}

#check ContractingPoint
#check ContractingCharts
#check ContractingReduction

end Langlands.Stabilization.Local.WeightedPadic.TraceImage.Separation
