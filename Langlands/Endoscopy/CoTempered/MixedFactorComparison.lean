import Langlands.Endoscopy.CoTempered.MixedPairing
import Langlands.Endoscopy.Classification.LocalAubertTransfer
import Langlands.Endoscopy.Classification.LocalAubertTranspose

/-! # The factor comparison of AGIKMS Lemma 4.4.4 (1) for two ordered sides -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet ECR
open scoped Classical

universe u v w i g r o a

/-- AGIKMS Lemma 4.4.4 (1), the identity of stable distributions in its proof, for the
packets of two ordered sides. The side `source` presents the parameter `ψ` by the key
`source.key`, and the side `target` presents `ψ̂` by `target.key`; the two factor groups
agree. Suppose that ECR1 holds at both keys; that `T` is the dual of the twisted GL
character at `source.key` in the sense of `PrincipalAubert`; that every connected test of
the target factor is matched at `source.key`; that every such matching pair gives a
matching pair at `target.key` on the same connected test, on which `T` is `β` times the
twisted GL character of `target.key`; and that on connected tests the dual virtual
character of `π` is `β(π) Θ_π̂`, with the duality and signs of `J`. Then the signed
transform of the source packet is `β` times the stable distribution of the target packet,
which is the `compare` field of `MixedPairing.Factor` for the duality `dual` and the
signs of `J`. -/
def MixedFactorComparisonStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} (D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B)
    (J : B.Duality) {x y : Key K} {L M : Multiset B.C.Block}
    (source : B.Side y L) (target : B.Side x M)
    (hg : target.factor.param.group = source.factor.param.group)
    (dual : B.S.Irr source.factor.param.group ≃ B.S.Irr target.factor.param.group) (β : ℂ)
    (T : PacketTable.AubertFamily.Twisted D source.key),
    (∀ π, HEq (dual π) (J.dual _ π)) →
    D.ECR1 source.key → D.ECR1 target.key →
    D.PrincipalAubert source.key J (D.L source.key).extendedTheta T →
    (∀ t : B.S.ConnectedTest target.factor.param.group, ∃ f,
      (D.L source.key).matching (D.L source.key).principal f
        (source.atKey rfl (cast (congrArg B.S.ConnectedTest hg) t))) →
    (∀ f (t : B.S.ConnectedTest target.factor.param.group),
      (D.L source.key).matching (D.L source.key).principal f
        (source.atKey rfl (cast (congrArg B.S.ConnectedTest hg) t)) →
      ∃ f', (D.L target.key).matching (D.L target.key).principal f' (target.atKey rfl t) ∧
        T f = β * (D.L target.key).extendedTheta f') →
    (∀ π (t : B.S.ConnectedTest (B.P source.key).group),
      J.virtual (B.P source.key) 0 π t.val = J.sign _ π * B.S.theta _ (J.dual _ π) t.val) →
    ∀ t : B.S.ConnectedTest target.factor.param.group,
      MixedPairing.transformed (P := source.factor.param) (Q := target.factor.param)
        (source.eq ▸ B.packet source.key) dual (J.sign _) t =
      β * B.S.connectedValue target.factor.param (target.eq ▸ B.packet target.key) t

end Langlands.Endoscopy.CoTempered
