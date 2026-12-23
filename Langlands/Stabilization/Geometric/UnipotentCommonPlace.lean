import Langlands.Stabilization.Geometric.UnipotentPlaceLevel

/-! # Simultaneous choice of the extra place

Keep the auxiliary groups at the original places fixed. Each needs
only its own finite list of exceptions, including those for its Levis.
The decrease of induction rank permits all lists to be combined.
-/

noncomputable section

open Langlands.Global
open scoped Classical

set_option autoImplicit false

universe u v w r

namespace Langlands.Stabilization.Geometric.CoefficientCase

variable {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {p : A.ζ.Part A.V} {V : Finset (Place F)}

attribute [local instance] OrbitalLevis.enumerate

local instance (E : EllipticRepresentatives.{u,v,w,r} F) : Fintype E.Index :=
  letI := E.finite
  Fintype.ofFinite _

/-- Local exclusions for the ambient group, for each Levi, and for
the compatibility with the proper endoscopic representatives. -/
structure PlaceExceptions (L : OrbitalLevis A) where
  ambient : Finset (FinitePlace F)
  levi : L.Index → Finset (FinitePlace F)
  transfer : A.C.proper.reps.Index → Finset (FinitePlace F)

namespace PlaceExceptions

variable {L : OrbitalLevis A} (E : PlaceExceptions L)

def bad : Finset (FinitePlace F) :=
  A.V.preimage Sum.inr (Sum.inr_injective.injOn) ∪ E.ambient ∪
    Finset.univ.biUnion E.levi ∪ Finset.univ.biUnion E.transfer

omit [DecidableEq (Place F)] in
theorem outside (q : FinitePlace F) : q ∉ E.bad ↔
    Sum.inr q ∉ A.V ∧ q ∉ E.ambient ∧ (∀ i, q ∉ E.levi i) ∧ ∀ e, q ∉ E.transfer e := by
  simp [bad]

end PlaceExceptions

/-- A choice of auxiliary groups at the old set and enlargements for
each group away from its own local exceptions. -/
structure PlaceFamily (F : Type u) [Field F] [NumberField F] [DecidableEq (Place F)]
    (V : Finset (Place F)) where
  member : ∀ B : CoefficientCase.{u,v,w,r} F, B.ζ.Part B.V → Prop
  places : ∀ {B a}, member B a → B.V = V
  L : ∀ {B a}, member B a → OrbitalLevis B
  H : ∀ {B a}, member B a → B.IdentityAuxiliaries a
  down : ∀ {B a} (b : member B a) e, member ((H b).aux e) ((H b).q e)
  exceptions : ∀ {B a} (b : member B a), PlaceExceptions (L b)
  atPlace : ∀ {B a} (b : member B a) q, q ∉ (exceptions b).bad →
    PlaceLevel (L b) a (insert (Sum.inr q) V)

namespace PlaceFamily

variable (D : PlaceFamily.{u,v,w,r} F V) (q : FinitePlace F)

/-- The place avoids the exceptions for this group and recursively
for every proper auxiliary group reached from it. -/
inductive Good : ∀ {B a}, D.member B a → Prop where
  | mk {B a} (b : D.member B a) (here : q ∉ (D.exceptions b).bad)
    (below : ∀ e, Good (D.down b e)) : Good b

variable {D q}

theorem Good.here {b : D.member A p} (h : D.Good q b) : q ∉ (D.exceptions b).bad := by
  cases h with
  | mk _ hq _ => exact hq

theorem Good.aux {b : D.member A p} (h : D.Good q b) (e : A.C.proper.reps.Index) :
    D.Good q (D.down b e) := by
  cases h with
  | mk _ _ he => exact he e

variable (D)

theorem common (hrec : CoefficientRecursionStatement.{u,v,w,r}) (b : D.member A p) :
    ∃ bad : Finset (FinitePlace F), ∀ q ∉ bad, D.Good q b := by
  suffices ∀ n, ∀ {B a} (c : D.member B a), B.G.inductionRank < n →
      ∃ bad : Finset (FinitePlace F), ∀ q ∉ bad, D.Good q c from
    this _ b (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero =>
    intro B a c h
    exact (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    intro B a c h
    have smaller (e : B.C.proper.reps.Index) :
        ((D.H c).aux e).G.inductionRank < n :=
      lt_of_lt_of_le ((hrec B.C).1 e) (Nat.le_of_lt_succ h)
    choose bad hb using fun e => ih (D.down c e) (smaller e)
    refine ⟨(D.exceptions c).bad ∪ Finset.univ.biUnion bad, ?_⟩
    intro q hq
    rw [Finset.mem_union, not_or] at hq
    exact .mk c hq.1 fun e => hb e q fun he =>
      hq.2 (Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _, he⟩)

variable (hi : UnipotentInductionStatement.{u,v,w,r})

def level (b : D.member A p) (q : FinitePlace F) (h : q ∉ (D.exceptions b).bad) :
    StableLevel A p (insert (Sum.inr q) V) :=
  (D.atPlace b q h).level hi

/-- The ordinary expansion involves a single group and its Levis. The
flag comparison involves only the immediate auxiliary groups. -/
structure Compatible : Prop where
  ordinary : ∀ {B a} (b : D.member B a) q (h : q ∉ (D.exceptions b).bad),
    Nonempty (D.level hi b q h).TestData
  flags : ∀ {B a} (b : D.member B a) q (h : q ∉ (D.exceptions b).bad)
    (k : ∀ e, q ∉ (D.exceptions (D.down b e)).bad),
    Nonempty ((D.H b).Comparison (D.level hi b q h)
      (fun e => D.level hi (D.down b e) q (k e)) q)

variable {D hi}

def Compatible.goodPlace (C : D.Compatible hi) (hrec : CoefficientRecursionStatement.{u,v,w,r})
    (b : D.member A p) (h : D.Good q b) : A.GoodPlaceData q := by
  have eqV := D.places b
  subst V
  refine {
    newPlace := (((D.exceptions b).outside q).mp h.here).1
    contains := fun {B a} R =>
      ∃ (c : D.member B a) (hc : D.Good q c), R = D.level hi c q hc.here
    covers := ?_
    inputs := ?_
    closed := ?_
  }
  · intro a ha
    have he : a = p := ha.unique (D.atPlace b q h.here).identity
    subst a
    exact ⟨_, b, h, rfl⟩
  · rintro B a _ ⟨c, hc, rfl⟩
    exact ⟨D.places c, (D.atPlace c q hc.here).inputs hi (C.ordinary c q hc.here)⟩
  · rintro B a _ ⟨c, hc, rfl⟩
    let k := fun e => (hc.aux e).here
    obtain ⟨T⟩ := C.flags c q hc.here k
    exact ⟨D.H c, fun e => D.level hi (D.down c e) q (k e),
      fun e => ⟨D.down c e, hc.aux e, rfl⟩, fun hs ht => ⟨T.transport hrec hs ht⟩⟩

theorem Compatible.exceptionalSet (C : D.Compatible hi)
    (hrec : CoefficientRecursionStatement.{u,v,w,r}) (b : D.member A p) :
    ∃ bad : Finset (FinitePlace F), ∀ q ∉ bad, Nonempty (A.GoodPlaceData q) := by
  obtain ⟨bad, h⟩ := D.common hrec b
  exact ⟨bad, fun q hq => ⟨C.goodPlace hrec b (h q hq)⟩⟩

end PlaceFamily
end Langlands.Stabilization.Geometric.CoefficientCase
