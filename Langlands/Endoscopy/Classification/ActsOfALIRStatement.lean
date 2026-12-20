import Langlands.Endoscopy.Classification.LocalIntertwining

/-! # From the distributional relation to the action on a fixed induction -/

namespace Langlands.Endoscopy.Classification.PacketTable.Transfers.Operators

universe u v w i g r o a h

/-- A finite group acting on each induction supplies a positive power equal
to the identity for the extended self-intertwiner of each word. -/
def FiniteActionOrderStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    (R : D.Operators) {x : Key K} (p : B.Presentation x)
    {H : Type h} [Group H] [Finite H] (word : p.Word → H),
    (∀ c : p.Class, ∃ A : H →* Module.End ℂ _,
      ∀ z, (R.selfMap p z c).toLinearMap = A (word z)) →
    ∀ (z : p.Word) (c : p.Class), ∃ n : ℕ, 0 < n ∧ (R.selfMap p z c).toLinearMap ^ n = 1

/-- The implication from (A-LIR) to (LIR) for one presentation and one
occurrence correspondence, allowing repeated classes in both packets. -/
def ActsOfALIRStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    (R : D.Operators) {x : Key K} (p : B.Presentation x) (N : p.Counts),
    R.Realizes p N → N.MultiplicityFree → N.Disjoint → B.Paired x → B.Independent x →
    D.ECR2 x → R.ALIR x →
    (∀ (z : p.Word) (c : p.Class), ∃ n : ℕ, 0 < n ∧ (R.selfMap p z c).toLinearMap ^ n = 1) →
    R.Acts p N

end Langlands.Endoscopy.Classification.PacketTable.Transfers.Operators
