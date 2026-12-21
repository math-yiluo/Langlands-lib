import Langlands.Endoscopy.Classification.LocalPackets
import Langlands.Endoscopy.ECR.SupportedBranching

/-! # Determination of packets with repeated labels and repeated characters -/

namespace Langlands.Endoscopy.Classification

universe u v w i g r o

/-- Full distributions determine a packet up to occurrence renumbering. With
compatible determinant actions the support required in ECR2 suffices. -/
def PacketDeterminationStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K)
    (P Q : ECR.Spectrum.PacketAt.{u,v,w,i,g,max g (r+1),o} B.S (B.P x)),
    let agrees := P.Matches Q (Equiv.refl _) (AddEquiv.refl _)
    let value := B.S.distribution (B.P x)
    ((∀ s f, value P s f = value Q s f) ↔ agrees) ∧
      ((B.C.kind (B.P x).group = .evenO →
        Nonempty (B.S.TwistComparison P Q (fun π => Finsupp.single π 1))) →
        ((∀ s f, B.S.Support (B.P x) s f → value P s f = value Q s f) ↔ agrees))

end Langlands.Endoscopy.Classification
