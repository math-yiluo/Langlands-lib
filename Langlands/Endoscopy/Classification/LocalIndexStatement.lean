import Langlands.Endoscopy.Classification.LocalIndex

/-! # Change of component index in local packet relations -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet

universe u v w i g r o a

/-- Compare on fixed tests first, then transport all three relations by
changing coordinates on the matching tests. -/
def LocalIndexStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K}, B.TrivialEndpoint →
    (∀ H, ((B.C.kind H).index : ℂ) = B.correction H * B.pointIndex H) ∧
    (∀ (P : ECR.Parameter.{u,v,w,i} B.C)
      (π : ECR.Spectrum.PacketAt.{u,v,w,i,g,max g (r+1),o} B.S P),
      (∀ s f, B.pointDistribution P π s f = B.correction P.group * B.S.distribution P π s f) ∧
      (∀ h : B.S.ConnectedTest P.group,
        B.pointDistribution P π 0 h.val = B.correction P.group * B.S.connectedValue P π h)) ∧
    (∀ {P : ECR.Parameter.{u,v,w,i} B.C} {s : A P.I}
      (E : ECR.Endoscopic.{u,v,w,i,g,max g (r+1),a,o,o} B.S P s) (h : E.Tests),
      B.pointProduct E h =
        (B.correction E.split.pos.param.group * B.correction E.split.neg.param.group) * E.value h) ∧
    ∀ (D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B) (x : Key K),
      (D.PointECR1 x ↔ D.row.ECR1 x) ∧
      (D.PointECR2 x ↔ D.row.ECR2 x) ∧
      ∀ R : D.Operators,
        (∀ (p : B.Presentation x) (z : p.Word) f,
          R.pointValue p z f = B.correction (B.P x).group * R.value p z f) ∧
        (R.PointALIR x ↔ R.row.ALIR x)

end Langlands.Endoscopy.Classification
