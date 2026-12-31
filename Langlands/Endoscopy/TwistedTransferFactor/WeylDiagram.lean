import Langlands.Endoscopy.TwistedTransferFactor.WeylComparison
import Langlands.Endoscopy.TwistedTransferFactor.DiagramFixed

/-! # The twist equation and the action on a matching diagram -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme SimultaneousTransfer TransferFactor LocalDuality GeometricDatum
open Parameter Generic Data
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

/-- The torus factor of any intermediary lift satisfies the twist equation.
Equivariance of the connected centralizer map gives the diagram action. -/
def WeylDiagramStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {α : G ≅ G} {β : H ≅ H}
    {N : NormData α β} {L : TwistedMatrixLGroup (WeilSide F)} {a : WeilSide F → ComplexGL L.n}
    {D : EndoscopicDatum L a} (C : DualChart N.chart D) (R : C.WeylActions (weilProjection F)),
    (∀ w, ∃! c, C.jG c = D.cocycle w ∧
      ∀ d, R.IsLift w d → ∀ v b, C.g * d * C.g⁻¹ = C.jG v * b → Commute b L.twist →
        v / pullDual N.chart.a.torusIso.hom v = C.s / dualAct (weilProjection F) R.ambient w C.s / c) ∧
    ∀ {J : GroupScheme (Spec (CommRingCat.of F))} {φ : J ≅ J}
      {E : Auxiliary β φ} {p : N.Pairs E} (A : Diagram N E p),
      (∀ σ (y : cocharacterLattice ((CommGroupScheme.baseChange (toAlgebraicClosure F)).obj A.T)),
        R.ambient σ (y ≫ A.j) = torusAction F (AlgebraicClosure F) A.T σ y ≫ A.j) →
      A.ChartAction C

end Langlands.Endoscopy.TwistedTransferFactor
