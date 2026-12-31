import Langlands.Endoscopy.TwistedTransferFactor.GeometricCoroot
import Langlands.Endoscopy.TwistedTransferFactor.DiagramOmega

/-! # Comparison of the two embeddings of the dual centre -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme AlgebraicFundamentalGroup SimultaneousTransfer LocalDuality
open GeometricDatum CentreLattice CentralPairing Multiplicative TransferFactor Parameter Generic Data
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

/-- An arbitrary centre chart factors uniquely through the pinned quotient on
complex points. The factor measures exactly the discrepancy on the image of
the connected centralizer in the algebraic fundamental group. -/
def DiagramCentreStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {α : G ≅ G} {β : H ≅ H} {φ : J ≅ J}
    {N : NormData α β} {E : Auxiliary β φ} {p : N.Pairs E} (A : Diagram N E p)
    {L : TwistedMatrixLGroup (WeilSide F)} {a : WeilSide F → ComplexGL L.n}
    {D : EndoscopicDatum L a} (C : DualChart N.chart D) {hG : IsConnectedReductive G}
    (Z : CentreChart (weilProjection F) hG L)
    (π : cocharacterLattice N.chart.P.torus →ₗ[ℤ] fundamentalGroup F G (AlgebraicClosure F) hG),
    IsGeometricProjection hG N.chart.P.inclusion π →
    let hT := IsTorus.of_iso A.e A.model.torus
    let q := torusFundamentalMap F (AlgebraicClosure F) A.T hT G hG A.inclusion
    let k := C.jG.comp (pull π)
    (∀ y, q y = π (y ≫ A.j)) ∧
    (∃! r, k.comp r = Z.j) ∧
    (∀ r, k.comp r = Z.j → Function.Injective r ∧
      (A.CentreCompatible C Z ↔ ∀ z y, r z (ofAdd (q y)) = z (ofAdd (q y)))) ∧
    (k = Z.j → A.CentreCompatible C Z)

end Langlands.Endoscopy.TwistedTransferFactor
