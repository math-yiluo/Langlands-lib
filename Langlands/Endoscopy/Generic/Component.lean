import Langlands.Endoscopy.Generic.Strong
import Mathlib.RepresentationTheory.Character

/-! # The finite character argument in the strong tempered packet conjecture -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Generic

universe i s v

/-- The coefficient of an occurrence in the generic part of the expansion. -/
def indicator (p : Prop) : ℂ := if p then 1 else 0

/-- Equation (†) at every nonidentity element of the component group. -/
def OffIdentity {I : Type i} [Fintype I] {S : Type s} [One S]
    (generic : I → Prop) (pairing : I → S → ℂ) : Prop :=
  ∀ x : S, x ≠ 1 → ∑ a : I, indicator (generic a) * pairing a x = 1

/-- The finite inference in AGIKMS D.3. The members need only inject into
irreducible isomorphism classes of the component group. -/
def ComponentStatement : Prop :=
  ∀ {I : Type i} [Fintype I] {S : Type s} [Group S] [Fintype S]
    {V : I → Type v} [∀ a, AddCommGroup (V a)] [∀ a, Module ℂ (V a)]
    [∀ a, FiniteDimensional ℂ (V a)] (ρ : ∀ a, Representation ℂ S (V a))
    [∀ a, (ρ a).IsIrreducible],
    (∀ a b, Nonempty ((ρ a).Equiv (ρ b)) → a = b) →
    1 < Fintype.card I → ∀ generic : I → Prop,
    OffIdentity generic (fun a => (ρ a).character) →
    Strong generic (fun a => (ρ a).character)

end Langlands.Endoscopy.Generic
