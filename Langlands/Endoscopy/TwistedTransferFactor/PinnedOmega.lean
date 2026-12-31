import Langlands.Endoscopy.TwistedTransferFactor.PinnedCentre
import Langlands.Endoscopy.TwistedTransferFactor.DiagramCentre
import Langlands.Endoscopy.TwistedTransferFactor.WeylDiagram

/-! # Restricting the character determined by the pinned dual torus -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme AlgebraicFundamentalGroup SimultaneousTransfer LocalDuality
open GeometricDatum CentreLattice CentralPairing Multiplicative TransferFactor Parameter Generic Data
universe u
attribute [local instance] pointsTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

/-- The restriction in KS Lemma 4.4.C, using the pinned torus coordinates for
the parameter and the rational maximal torus of the diagram. -/
def PinnedOmegaStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {α : G ≅ G} {β : H ≅ H} {φ : J ≅ J}
    {N : NormData α β} {E : Auxiliary β φ} {p : N.Pairs E} (A : Diagram N E p)
    {L : TwistedMatrixLGroup (WeilSide F)} {a : WeilSide F → ComplexGL L.n}
    {D : EndoscopicDatum L a} (C : DualChart N.chart D), C.RootGenerated → IsClosedEmbedding C.jG →
    ∀ (R : C.WeylActions (weilProjection F)), DiagramTransport N.chart.P A.x R.ambient →
    ∀ (hG : IsConnectedReductive G)
      (art : Subgroup (WeilSide F) → WeilSide F → (AlgebraicClosure F)ˣ)
      (P : TorusPairingFamily F (AlgebraicClosure F) (WeilSide F)),
      Toral.IsTorusCorrespondence F (AlgebraicClosure F) (weilProjection F) art P →
      A.ChartAction C ∧ ∀ π, IsGeometricProjection hG N.chart.P.inclusion π →
      ∀ n : Convention,
        let realizes := fun (z : WeilSide F → ComplexGL L.n) (χ : rationalPoints G →* ℂˣ) =>
          ∃ b : Cochain (AlgebraicClosure F) (WeilSide F) hG, (∀ w, C.jG (pull π (b w)) = z w) ∧
            Corresponds (weilProjection F) P n hG b χ
        (∃! χ, realizes a χ) ∧ (∀ χ, realizes a χ ↔ realizes D.cocycle χ) ∧
        ∀ χ, realizes a χ → χ.comp (rationalPoints.map (identityComponentι A.model.Z ≫ A.model.i)) = 1

end Langlands.Endoscopy.TwistedTransferFactor
