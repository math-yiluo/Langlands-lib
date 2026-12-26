import Langlands.Stabilization.Local.Weighted.InductionStatement

/-! # Proof of the local induction scheme -/

universe u v

namespace Langlands.Stabilization.Local.Weighted

/-- Every triplet allowed by `TripletPrior` has strictly smaller `tripletRank`. -/
theorem tripletRank_lt_of_tripletPrior {k' : TripletKind} {d' : Nat} {k : TripletKind}
    {d : Nat} (h : TripletPrior k' d' k d) : tripletRank k' d' < tripletRank k d := by
  unfold tripletRank
  rcases h with ⟨rfl, hd⟩ | ⟨rfl, hk, hd⟩
  · split <;> omega
  · split <;> first | omega | contradiction

/-- Simultaneous induction: strong induction on `tripletRank` over all triplets of a
given rank, and inside a fixed triplet strong induction on the height of the Levi space. -/
theorem weightedStep_induction {T : Type u} {Levi : T → Type v} (kind : T → TripletKind)
    (dimSC : T → Nat) (larger : ∀ t, Levi t → Levi t → Prop) (height : ∀ t, Levi t → Nat)
    (hheight : ∀ (t : T) (M L : Levi t), larger t M L → height t L < height t M)
    (P : ∀ t, Levi t → Prop) (hstep : WeightedStep kind dimSC larger P) (t : T) (M : Levi t) :
    P t M := by
  suffices H : ∀ n, ∀ t, tripletRank (kind t) (dimSC t) = n → ∀ M, P t M from H _ t rfl M
  intro n
  induction n using Nat.strongRecOn with
  | _ n ihn =>
    intro t ht M
    suffices H' : ∀ m, ∀ M : Levi t, height t M = m → P t M from H' _ M rfl
    intro m
    induction m using Nat.strongRecOn with
    | _ m ihm =>
      intro M hM
      refine hstep t M ⟨fun t' ht' L => ?_, fun L hL => ?_⟩
      · exact ihn _ (ht ▸ tripletRank_lt_of_tripletPrior ht') t' rfl L
      · exact ihm _ (hM ▸ hheight t M L hL) L rfl

/-- The justification of the local induction scheme. -/
theorem weightedInductionPrinciple : WeightedInductionPrinciple.{u, v} :=
  ⟨fun _ _ _ _ h => tripletRank_lt_of_tripletPrior h,
    fun kind dimSC larger height hheight P hstep t M =>
      weightedStep_induction kind dimSC larger height hheight P hstep t M⟩

end Langlands.Stabilization.Local.Weighted

#check @Langlands.Stabilization.Local.Weighted.weightedInductionPrinciple
