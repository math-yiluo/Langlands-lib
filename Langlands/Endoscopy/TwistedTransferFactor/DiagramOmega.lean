import Langlands.Endoscopy.TwistedTransferFactor.DiagramFixed
import Langlands.Endoscopy.LocalDuality.TorusRestriction
import Langlands.Endoscopy.TransferFactor.ToralRelativeStatements
import Langlands.GroupScheme.Torus.MaximalTransport

/-! # The twisting character on the connected twisted centralizer -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme AlgebraicFundamentalGroup SimultaneousTransfer LocalDuality
open GeometricDatum CentreLattice CentralPairing Multiplicative TransferFactor Parameter Generic Data
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace GeometricDatum.Diagram

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {α : G ≅ G} {β : H ≅ H} {φ : J ≅ J}
  {N : NormData α β} {E : Auxiliary β φ} {p : N.Pairs E}

/-- The inclusion of the torus used to present the connected twisted centralizer. -/
abbrev inclusion (A : Diagram N E p) : A.T.toGrp ⟶ G :=
  A.e.hom ≫ identityComponentι A.model.Z ≫ A.model.i

/-- Restriction of a dual central element in the chart agrees with precomposition
by the map on algebraic fundamental groups, evaluated on geometric cocharacters. -/
def CentreCompatible (A : Diagram N E p)
    {L : TwistedMatrixLGroup (WeilSide F)} {a : WeilSide F → ComplexGL L.n}
    {D : EndoscopicDatum L a} (C : DualChart N.chart D) {hG : IsConnectedReductive G}
    (Z : CentreChart (weilProjection F) hG L) : Prop :=
  let hT := IsTorus.of_iso A.e A.model.torus
  ∀ z t, Z.j z = C.jG t →
    ∀ y : cocharacterLattice ((CommGroupScheme.baseChange (toAlgebraicClosure F)).obj A.T),
      z (ofAdd (torusFundamentalMap F (AlgebraicClosure F) A.T hT G hG A.inclusion y)) =
        t (ofAdd (y ≫ A.j))

end GeometricDatum.Diagram

/-- In compatible coordinates the restricted central parameter is the coboundary
of the inverse endoscopic coordinate. Both normalizations of the twisting character
are trivial on rational points of the identity component. -/
def DiagramOmegaStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {α : G ≅ G} {β : H ≅ H} {φ : J ≅ J}
    {N : NormData α β} {E : Auxiliary β φ} {p : N.Pairs E} (A : Diagram N E p)
    {L : TwistedMatrixLGroup (WeilSide F)} {a : WeilSide F → ComplexGL L.n}
    {D : EndoscopicDatum L a} (C : DualChart N.chart D) {hG : IsConnectedReductive G}
    (Z : CentreChart (weilProjection F) hG L), A.ChartAction C → A.CentreCompatible C Z →
    let hT := IsTorus.of_iso A.e A.model.torus
    let hI := hT.isConnectedReductive_of_fieldSplitting
    (∃! t : Points (fundamentalGroup F A.T.toGrp (AlgebraicClosure F) hI),
      (∀ y, t (ofAdd (torusToFundamental F (AlgebraicClosure F) A.T hT y)) =
        (C.s (ofAdd (y ≫ A.j)))⁻¹) ∧
      ∀ c, Represents Z D.cocycle c →
        CentralPairing.restrict hI hG A.inclusion c = boundary (weilProjection F) hI t) ∧
    ∀ (art : Subgroup (WeilSide F) → WeilSide F → (AlgebraicClosure F)ˣ)
      (P : TorusPairingFamily F (AlgebraicClosure F) (WeilSide F)),
      Toral.IsTorusCorrespondence F (AlgebraicClosure F) (weilProjection F) art P →
      ∀ n χ, Omega P n Z a χ → χ.comp (rationalPoints.map (identityComponentι A.model.Z ≫ A.model.i)) = 1

end Langlands.Endoscopy.TwistedTransferFactor
