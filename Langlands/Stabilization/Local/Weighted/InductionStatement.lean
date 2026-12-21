import Langlands.Stabilization.Local.Weighted.Induction

/-! # Justification of the local induction scheme -/

universe u v

namespace Langlands.Stabilization.Local.Weighted

/-- The two induction measures justify simultaneous induction with the
prescribed hypotheses, for any family of triplets and their Levi spaces. -/
def WeightedInductionPrinciple : Prop :=
  (∀ (k' : TripletKind) (d' : Nat) (k : TripletKind) (d : Nat),
    TripletPrior k' d' k d → tripletRank k' d' < tripletRank k d) ∧
  ∀ {T : Type u} {Levi : T → Type v} (kind : T → TripletKind) (dimSC : T → Nat)
    (larger : ∀ t, Levi t → Levi t → Prop) (height : ∀ t, Levi t → Nat),
    (∀ (t : T) (M L : Levi t), larger t M L → height t L < height t M) →
    ∀ P : ∀ t, Levi t → Prop, WeightedStep kind dimSC larger P → ∀ t M, P t M

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.WeightedInductionPrinciple
