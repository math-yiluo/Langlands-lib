import Langlands.Endoscopy.Nonstandard.Triple

/-! # Stable regular Lie classes for a nonstandard pair -/

noncomputable section
namespace Langlands.Endoscopy.Nonstandard

open Weighted

variable {F K : Type} [Field F] [Field K] [Algebra F K]

/-- A nonempty rational locus of a regular geometric toral class. -/
def RegularStableClass (A : DiagramPinned F K) :=
  {C : Set A.lie // C.Nonempty ∧ ∃ X, ToralRegular X ∧ C = stableToralClass A.pin X}

variable {A B : DiagramPinned F K}

/-- The graph on rational Lie elements. The one geometric torus parameter
is allowed to vary across a full geometric Weyl orbit. -/
def LeviTriple.Corresponds [CharZero K] (T : LeviTriple A B) (Y : A.lie) (Z : B.lie) : Prop :=
  ∃ X, ToralRegular X ∧ Y ∈ stableToralClass A.pin X ∧
    Z ∈ stableToralClass B.pin (T.lieMap X)

/-- The torus isomorphism identifies the fixed regular orbits. The resulting
bijection of stable classes is characterized on every pair of representatives. -/
def TripleClassesStatement : Prop :=
  ∀ {F K : Type} [Field F] [CharZero F] [Field K] [CharZero K] [Algebra F K] [IsAlgClosure F K]
    {A B : DiagramPinned F K} (T : LeviTriple A B),
    (∀ X, ToralRegular X ↔ ToralRegular (T.lieMap X)) ∧
    (∀ X, IsFixedToralClass A.pin X ↔ IsFixedToralClass B.pin (T.lieMap X)) ∧
    (∀ X X', toralOrbit Set.univ X = toralOrbit Set.univ X' ↔
      toralOrbit Set.univ (T.lieMap X) = toralOrbit Set.univ (T.lieMap X')) ∧
    ∃! e : RegularStableClass A ≃ RegularStableClass B,
      ∀ C D, ∀ Y ∈ C.val, ∀ Z ∈ D.val, e C = D ↔ T.Corresponds Y Z

end Langlands.Endoscopy.Nonstandard
