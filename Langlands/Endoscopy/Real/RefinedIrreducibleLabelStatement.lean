import Langlands.Endoscopy.Real.OuterCoset
import Mathlib.RepresentationTheory.Character
import Mathlib.RepresentationTheory.Irreducible

/-! # Irreducible labels over a descending connected character -/

namespace Langlands.Endoscopy.Real

universe d t a v

/-- The restriction of a refined representation contains the prescribed pullback
character if it has a nonzero vector on which the subgroup acts by that character. -/
def ContainsKernelLabel {D : Type d} [Group D] {C : Type t} [Group C] {A : Type a} [Group A]
    (p : D →* C) (q : C →* A) (η : q.ker →* ℂˣ)
    {V : Type v} [AddCommGroup V] [Module ℂ V] (R : Representation ℂ D V) : Prop :=
  ∃ x : V, x ≠ 0 ∧ ∀ g : (q.comp p).ker,
    R g.val x = (η ⟨p g.val, g.property⟩ : ℂ) • x

/-- When the ordinary group is abelian, the irreducible refined labels containing
the connected character are exactly the inflations of its scalar extensions.
The dual character at the inverse is the ordinary label value. -/
def RefinedIrreducibleLabelStatement : Prop :=
  ∀ {D : Type d} [Group D] {C : Type t} [CommGroup C] {A : Type a} [Group A]
    (p : D →* C), Function.Surjective p → ∀ (q : C →* A) (η : q.ker →* ℂˣ)
    {V : Type v} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (R : Representation ℂ D V),
    (R.IsIrreducible ∧ ContainsKernelLabel p q η R ↔
      ∃! ρ : ComponentExtension q η,
        Nonempty (Representation.Equiv R (Langlands.characterRepresentation (ρ.val.comp p)))) ∧
    ∀ ρ : ComponentExtension q η,
      Nonempty (Representation.Equiv R (Langlands.characterRepresentation (ρ.val.comp p))) →
      R.IsIrreducible ∧ ContainsKernelLabel p q η R ∧
        ∀ r : D, R.dual.character r⁻¹ = (ρ.val (p r) : ℂ)

end Langlands.Endoscopy.Real
