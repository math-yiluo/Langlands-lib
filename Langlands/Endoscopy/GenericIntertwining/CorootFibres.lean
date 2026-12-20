import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-! # Exact fibres of restriction in the lift discrepancy -/

namespace Langlands.Endoscopy.GenericIntertwining

open scoped Pointwise

universe t i

namespace CorootFibres

variable {T : Type t} {I : Type i} [AddCommGroup T] [DecidableEq T]
  [AddCommGroup I] [DecidableEq I] (P : Finset T)

/-- The positive dual Levi weights are the nonzero restrictions of positive coroots. -/
def positive (r : T →+ I) := (P.image r).erase 0

/-- The positive coroots taken negative by `a` and positive by `ba`. -/
def returning (a b : T →+ T) := P.filter fun α => -a α ∈ P ∧ b (a α) ∈ P

/-- The first-source dual weights of sign pattern `+,-,+`. -/
def weights (r s t : T →+ I) (u v : I →+ I) :=
  (positive P r ∪ -positive P r).filter fun β =>
    β ∈ positive P r ∧ -u β ∈ positive P s ∧ v (u β) ∈ positive P t

/-- An absolute Weyl action and its action after restriction to the two centres. -/
structure Step (r s : T →+ I) (a : T →+ T) (u : I →+ I) : Prop where
  signed : ∀ α ∈ P ∪ -P, a α ∈ P ∪ -P
  comm : ∀ α, s (a α) = u (r α)
  nonzero : ∀ β ∈ positive P r, u β ≠ 0

/-- Endomorphisms preserving the signed coroot set and the restriction,
for example Levi Weyl and based diagram symmetries. -/
structure Symmetry (r : T →+ I) (g : T →+ T) : Prop where
  inj : Function.Injective g
  signed : ∀ α ∈ P ∪ -P, g α ∈ P ∪ -P
  invariant : ∀ α, r (g α) = r α

end CorootFibres

open CorootFibres

/-- Passage to restricted roots commutes with the returning sets, and
every symmetry of restriction preserves each full weight fibre. -/
def CorootFibresStatement : Prop :=
  ∀ {T : Type t} {I : Type i} [AddCommGroup T] [DecidableEq T]
    [AddCommGroup I] [DecidableEq I] (P : Finset T) (r s t : T →+ I)
    (a b : T →+ T) (u v : I →+ I), Disjoint P (-P) →
    Disjoint (positive P r) (-positive P r) → Disjoint (positive P s) (-positive P s) →
    Disjoint (positive P t) (-positive P t) → Step P r s a u → Step P s t b v →
    (∀ α ∈ P, r α = 0 → a α ∈ P) →
    (∀ β ∈ positive P r ∪ -positive P r, u β ∈ positive P s ∪ -positive P s) ∧
    (∀ β ∈ positive P s ∪ -positive P s, v β ∈ positive P t ∪ -positive P t) ∧
    (returning P a b).image r = weights P r s t u v ∧
    ∀ β ∈ weights P r s t u v,
      (returning P a b).filter (fun α => r α = β) = P.filter (fun α => r α = β) ∧
      ∀ g : T →+ T, Symmetry P r g →
        ((returning P a b).filter (fun α => r α = β)).image g =
          (returning P a b).filter (fun α => r α = β)

end Langlands.Endoscopy.GenericIntertwining
