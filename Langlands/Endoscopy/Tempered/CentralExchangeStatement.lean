import Langlands.Endoscopy.Tempered.SinglePairStatement
import Langlands.Endoscopy.Classification.SwapOrdered

/-! # Central shift and exchange of ordered endoscopic factors -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet

universe u v w i g r o a

namespace InducedLabels

/-- Reverse the two rows of stable orbital integrals at the same regular index. -/
def reverseOrbits {L H J : LocalGroup.{g}} (O : LocalGroup.OrderedOrbits L H J) :
    LocalGroup.OrderedOrbits L J H where
  Regular := O.Regular
  source := O.source
  pos := O.neg
  neg := O.pos

/-- For the missing representatives the two factors exchange their group
indices and twisting characters. The ordered orbital data realize matching
and the reversed rows cover the rows required after the shift. -/
def ExchangeRows {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} (D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B)
    {x : Key K} (q : B.Presentation x) : Prop :=
  ∀ s, ¬ZeroOnSecond q s →
    let d := D.choice x s
    let t := s + z _
    let d' := D.choice x t
    d'.pos.key.G = d.neg.key.G ∧ d'.neg.key.G = d.pos.key.G ∧
      d'.pos.factor.eta = d.neg.factor.eta ∧ d'.neg.factor.eta = d.pos.factor.eta ∧
      ∃ (Y : D.OrderedCuts x s) (Z : D.OrderedCuts x t),
        Y.Realizes ∧ Z.Realizes ∧ (reverseOrbits Y.groupOrbits).Covers Z.groupOrbits

end InducedLabels

open InducedLabels

/-- At a parameter consisting entirely of good blocks, compatible choices
of ordered orbital data give the central comparison of matching tests. -/
def CentralExchangeStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} (D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B)
    {x : Key K} (q : B.Presentation x),
    PacketTable.SemisimpleParameters K → (∀ y, B.Presents y) →
    (B.P x).bad = 0 → ExchangeRows D q →
      (B.C.kind (B.P x).group = .evenO → (B.P x).family.det (z _) = 0) ∧
      CentralMatches D q

end Langlands.Endoscopy.Tempered
