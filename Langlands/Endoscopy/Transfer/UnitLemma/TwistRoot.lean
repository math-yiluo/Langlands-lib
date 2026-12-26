import Langlands.Endoscopy.SimultaneousTransfer.GeometricNorm
import Langlands.Endoscopy.Weighted.LocalExponential

/-! # The twist determinant in the unramified range -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Transfer.UnitLemma
open Langlands.GroupScheme SimultaneousTransfer
universe u

/-- Under Waldspurger's (H1) the pinned torus action has order prime to the
residue characteristic and the twist coefficient of MW I.2.4 is one. -/
def TwistRootStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (G H : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    (α : G ≅ G) (θ : H ≅ H) (N : NormData α θ),
    FiniteGeometricOuterOrder α → Weighted.WaldspurgerGroupBound F G →
    let a := Aut.of N.chart.a.torusIso
    IsOfFinOrder a ∧ (ringChar (LocalField.ResidueField F)).Coprime (orderOf a) ∧
      LocalField.residueNormalizedAbsoluteValue F N.det = 1 ∧ N.twistRoot = 1

end Langlands.Endoscopy.Transfer.UnitLemma
