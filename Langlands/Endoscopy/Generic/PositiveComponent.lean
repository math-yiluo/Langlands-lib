import Langlands.Endoscopy.Generic.Component

/-! # The generic packet criterion with positive integral character sums -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Generic
universe i s v

/-- The regular coefficient at each proper class is a positive integer.
The integer may depend on the class. -/
def PositiveOffIdentity {I : Type i} [Fintype I] {S : Type s} [One S]
    (generic : I → Prop) (pairing : I → S → ℂ) : Prop :=
  ∀ x : S, x ≠ 1 → ∃ n : ℕ, 0 < n ∧ ∑ a : I, indicator (generic a) * pairing a x = n

/-- Positive integral counts from the lower packets suffice for the finite
component group argument. -/
def PositiveComponentStatement : Prop :=
  ∀ {I : Type i} [Fintype I] {S : Type s} [Group S] [Fintype S]
    {V : I → Type v} [∀ a, AddCommGroup (V a)] [∀ a, Module ℂ (V a)]
    [∀ a, FiniteDimensional ℂ (V a)] (ρ : ∀ a, Representation ℂ S (V a))
    [∀ a, (ρ a).IsIrreducible],
    (∀ a b, Nonempty ((ρ a).Equiv (ρ b)) → a = b) →
    1 < Fintype.card I → ∀ generic : I → Prop,
    PositiveOffIdentity generic (fun a => (ρ a).character) →
    OffIdentity generic (fun a => (ρ a).character) ∧ Strong generic (fun a => (ρ a).character)

end Langlands.Endoscopy.Generic
