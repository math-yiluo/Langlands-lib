import Langlands.Endoscopy.Tempered.ResidualTransferStatement
import Langlands.Representation.Character.WeightedTest

noncomputable section

namespace Langlands.Endoscopy.Tempered

open Langlands.Endoscopy.Classification Packet
open scoped Classical

universe u v w i g r o

section
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K)

/-- The paired action commutes with every morphism of restrictions,
including those between two different full packet occurrences. -/
def ResidualNatural (s : A (B.P x).I) (ε : (B.group x).X) : Prop :=
  ∀ (a b : (B.packet x).Occ)
    (f : Representation.IntertwiningMap (residualRep B x a) (residualRep B x b)),
    f.toLinearMap ∘ₗ (B.sign x a s • packetRep B x a ε) =
      (B.sign x b s • packetRep B x b ε) ∘ₗ f.toLinearMap

/-- The designated representative of the component determined by `s`.
For even orthogonal groups the determinant character, involution and
packet permutation concern the same two components. -/
def ResidualComponent (s : A (B.P x).I) (ε : (B.group x).X) : Prop :=
  (B.C.kind (B.P x).group ≠ .evenO ∧ ε = 1) ∨
  (B.C.kind (B.P x).group = .evenO ∧ B.Independent x ∧
    B.S.ComponentTests (B.P x).group ∧
    (∃ d : B.S.DetTwist (B.P x).group, Nonempty (B.Action x d)) ∧
    ∃ (χ : (B.group x).X →* ℂˣ) (e : (B.group x).X),
      (∀ z, (χ z : ℂ) = if z ∈ (B.group x).identity then 1 else -1) ∧
      e ∉ (B.group x).identity ∧ e ^ 2 = 1 ∧
      ε = if s ∈ (B.P x).family.plus then 1 else e)

end

/-- Descent of the full paired action to the connected constituents. -/
def ResidualNaturalityStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K),
    (∀ a b, (B.packet x).label a = (B.packet x).label b → (B.packet x).pairing a =
      (B.packet x).pairing b) →
    ∀ (s : A (B.P x).I) (ε : (B.group x).X),
      ResidualComponent B x s ε → ResidualNatural B x s ε

end Langlands.Endoscopy.Tempered
