import Langlands.Endoscopy.Classification.LateFamilies
import Langlands.Endoscopy.Real.ProductRealIrreducible

/-! # Ordinary archimedean constituents in relative general position -/

noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Langlands.Endoscopy.Classification
open Parameter Parameter.GlobalGL Real.ProductGlobalization

universe i
namespace Late

/-- Sign of the determinant on the nonidentity real Weil component. -/
def realDet (m : ℕ+) (orth : Prop) (line : ℤˣ) : ℤˣ :=
  if orth then (-1) ^ (m.val / 2) * line ^ (m.val % 2) else 1

/-- Each plane has the given type. Only an odd rank has a line. -/
def realKind (m : ℕ+) (orth : Prop) (line : ℤˣ) : Slots m → Kind :=
  Sum.elim (fun _ => if orth then .orthogonal else .symplectic) (fun _ => .line line)

variable {I : Type i} (m : I → ℕ+) (orth : I → Prop) (line : I → ℤˣ)

/-- The generic part of one parent, with each constituent taken once. -/
def realParent (k : ∀ j, Slots (m j) → ℕ) (j : I) : FormalSum RealLabels :=
  Finset.univ.val.map fun a => realBlockOf (realKind (m j) (orth j) (line j) a) (k j a)

/-- Separated positive plane weights, the actual Weil constituents, and their
combined determinant. A line can occur in several different parents. -/
structure RealRows (B : ℕ) (a : (Σ j, Fin ((m j).val / 2)) → ℕ)
    (k : ∀ j, Slots (m j) → ℕ) : Prop where
  valid : ∀ j b, (realKind (m j) (orth j) (line j) b).Weight (k j b)
  rank : ∀ j, (∑ b, (realKind (m j) (orth j) (line j) b).rank.val) = (m j).val
  irreducible : ∀ j b, (rowAction (realKind (m j) (orth j) (line j) b) (k j b)).IsIrreducible
  parity : ∀ j b, HasParity (.untwisted _)
    (rowRep (realKind (m j) (orth j) (line j) b) (k j b)).val (if orth j then 1 else -1)
  det : ∀ j, sumDet (realParent m orth line k j) = realMark (realDet (m j) (orth j) (line j))
  distinct : ∀ j, (realParent m orth line k j).Nodup
  large : ∀ j b, B < k j (.inl b)
  gap : ∀ j b l c, a ⟨j,b⟩ < a ⟨l,c⟩ → k j (.inl b) + B < k l (.inl c)
  shared : ∀ j l, j ≠ l → ∀ r ∈ realParent m orth line k j, r ∈ realParent m orth line k l →
    Odd (m j).val ∧ Odd (m l).val ∧ line j = line l ∧ r = realBlockOf (.line (line j)) 0

end Late

open Late in
/-- At one real place choose constituents of all the parents in any prescribed
order of the planes, with a common lower bound on weights and gaps. -/
def LateRealRowsStatement : Prop :=
  ∀ {I : Type i} (m : I → ℕ+) (orth : I → Prop) (line : I → ℤˣ),
    (∀ j, ¬ orth j → Even (m j).val) →
    ∀ (B : ℕ) (a : (Σ j, Fin ((m j).val / 2)) → ℕ), Function.Injective a →
    ∃ k, RealRows m orth line B a k

end Langlands.Endoscopy.Classification
