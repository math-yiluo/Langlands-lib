/-! # The local induction hypotheses of Mœglin and Waldspurger -/

universe u v

namespace Langlands.Stabilization.Local.Weighted

/-- The three cases in the local induction. A `K`-triplet has its own branch. -/
inductive TripletKind
  | quasiSplitInner
  | other
  | kTriplet
  deriving DecidableEq

/-- Which triplets of kind `earlier` and dimension `d'` may be used for a triplet
of kind `current` and dimension `d`? Both dimensions are those of the simply
connected cover of the derived group. -/
def TripletPrior (earlier : TripletKind) (d' : Nat) (current : TripletKind) (d : Nat) : Prop :=
  (earlier = current ∧ d' < d) ∨
  (earlier = .quasiSplitInner ∧ current ≠ .quasiSplitInner ∧ d' ≤ d)

/-- An auxiliary natural number for the outer induction. -/
def tripletRank (kind : TripletKind) (d : Nat) : Nat :=
  2 * d + if kind = .quasiSplitInner then 0 else 1

/-- The simultaneous hypotheses at `M` in `t`. Use `larger t M L` for a
strict enlargement of the Levi space inside the same triplet. -/
def WeightedIH {T : Type u} {Levi : T → Type v} (kind : T → TripletKind)
    (dimSC : T → Nat) (larger : ∀ t, Levi t → Levi t → Prop)
    (P : ∀ t, Levi t → Prop) (t : T) (M : Levi t) : Prop :=
  (∀ t' : T, TripletPrior (kind t') (dimSC t') (kind t) (dimSC t) → ∀ L : Levi t', P t' L) ∧
  (∀ L : Levi t, larger t M L → P t L)

/-- The step for the whole collection of assertions `P`. -/
def WeightedStep {T : Type u} {Levi : T → Type v} (kind : T → TripletKind)
    (dimSC : T → Nat) (larger : ∀ t, Levi t → Levi t → Prop)
    (P : ∀ t, Levi t → Prop) : Prop :=
  ∀ (t : T) (M : Levi t), WeightedIH kind dimSC larger P t M → P t M

end Langlands.Stabilization.Local.Weighted
