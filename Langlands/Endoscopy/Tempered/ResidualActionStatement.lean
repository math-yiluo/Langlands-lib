import Langlands.Endoscopy.Tempered.OuterPairingStatement
import Langlands.Endoscopy.Generic.SplitTrace
import Langlands.Representation.Character.WeightedTest

noncomputable section
open scoped Classical

namespace Langlands.Endoscopy.Tempered

open Langlands.Endoscopy.Classification Packet

universe u v w i g r o j b

/-- Recover the determinant action from the full and connected label maps.
The fiber condition concerns only representation classes, without signs. -/
def ResidualActionStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K),
    B.C.kind (B.P x).group = .evenO →
    (B.P x).family.det (z (B.P x).I) = 0 →
    (B.group x).haar.Regular → (B.packet x).MultiplicityFree → B.PairingBijection x →
    ∀ {J : Type j} [Fintype J]
      (L : Generic.ConnectedLabels.{u,v,w,i,g,max g (r+1),o,j,b} (B.packet x) J)
      (χ : (B.group x).X →* ℂˣ),
      Function.Injective L.η →
      (∀ z, (χ z : ℂ) = if z ∈ (B.group x).identity then 1 else -1) →
      (∀ a, ∃ c, Nonempty ((packetRep B x c).Equiv (twist χ (packetRep B x a)))) →
      (∀ a c, L.ρ c = L.ρ a ↔ c = a ∨
        Nonempty ((packetRep B x c).Equiv (twist χ (packetRep B x a)))) →
      B.Independent x ∧ B.S.ComponentTests (B.P x).group ∧
      (∃ d : B.S.DetTwist (B.P x).group, Nonempty (B.Action x d)) ∧
      ∀ a, Nonempty ((packetRep B x a).Equiv (twist χ (packetRep B x a))) ↔
        ∀ s, s ∈ (B.P x).family.plus

end Langlands.Endoscopy.Tempered
