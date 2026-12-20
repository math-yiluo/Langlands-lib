import Langlands.Endoscopy.Classification.LocalPackets

/-! # Character independence for the local packet table -/

namespace Langlands.Endoscopy.Classification

universe u v w i g r o

/-- Independence for every admissible irreducible class of a local point
group, and for the actual functions on tests in each packet table. -/
def LocalIndependenceStatement : Prop :=
  (∀ L : LocalGroup.{g}, LinearIndependent ℂ (LocalGroup.theta.{g,r} L)) ∧
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K), B.Independent x

end Langlands.Endoscopy.Classification
