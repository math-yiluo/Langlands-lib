import Langlands.Ngo.GoodCharacteristic

/-! # Weyl conjugacy of the subsystem vanishing on a toral Lie point -/

universe u v w z

namespace Langlands.Ngo

/-- A point of the toral Lie space, viewed as an additive map out of the
character lattice, has a Weyl translate with standard vanishing subsystem.
The rational functional exhibits the corresponding closed chamber face. -/
def ToralZeroSubsystemStatement : Prop :=
  ∀ {k : Type u} [Field k] {ι : Type v} [Finite ι] {X : Type w} {Y : Type z}
    [AddCommGroup X] [AddCommGroup Y] [Module.Free ℤ X] [Module.Finite ℤ X]
    (P : RootDatum ι X Y) [P.IsReduced] [Finite P.weylGroup] (b : P.Base),
    IsUnit (Nat.card P.weylGroup : k) →
    ∀ t : X →+ k, ∃ (w : P.weylGroup) (l : X →+ ℚ),
      (∀ i ∈ b.support, 0 ≤ l (P.root i)) ∧
      (∀ i, t (w • P.root i) = 0 ↔ l (P.root i) = 0) ∧
      (∀ i, t (w • P.root i) = 0 ↔ P.root i ∈
        Submodule.span ℤ (P.root '' {j | j ∈ b.support ∧ t (w • P.root j) = 0}))

end Langlands.Ngo

#check Langlands.Ngo.ToralZeroSubsystemStatement
#print axioms Langlands.Ngo.ToralZeroSubsystemStatement
