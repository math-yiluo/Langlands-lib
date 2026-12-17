import Langlands.Endoscopy.Weighted.DiagramRootScale

/-! # The semisimple part of the inverse in a twisted centralizer diagram -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Nonstandard

universe u
variable {D D' E A B : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}

/-- Rational spanning conditions on the two lattices of a semisimple group. -/
def DiagramSemisimple (C : BasedDatum.{0,0,0}) : Prop :=
  Submodule.span ℚ (C.roots Set.univ) = ⊤ ∧
  Submodule.span ℚ (C.coroots Set.univ) = ⊤

/-- Compatibility of the based actions with the labels and lengths of the matched roots. -/
structure DiagramBasedActions (P : DiagramRootTable T) {Γ : Type u} [Group Γ]
    (a : Γ →* A.datum.Aut) (b : Γ →* B.datum.Aut) : Prop where
  first : ∀ g, (a g).indexEquiv '' A.simple = A.simple
  second : ∀ g, (b g).indexEquiv '' B.simple = B.simple
  intertwine : ∀ g i, P.matchRoot ((a g).indexEquiv i) = (b g).indexEquiv (P.matchRoot i)
  scale : ∀ g i, P.multiplier ((a g).indexEquiv i) = P.multiplier i

/-- The inverse to the integral comparison on the semisimple summands.
The projection identity holds on the entire second cocharacter lattice. -/
structure IsDiagramIsogeny (P : DiagramRootTable T) (ψ : Isogeny A B) : Prop where
  project : ∀ y, T.e₁.toIntLinearMap.baseChange ℚ (ψ.push.symm (ratMap B.Y y)) =
    ratMap D'.Y (T.π (T.f (T.e₂ y)))
  push : ∀ i, ψ.push (ratMap A.Y (A.datum.coroot i)) =
    (P.multiplier i : ℚ)⁻¹ • ratMap B.Y (B.datum.coroot (P.matchRoot i))
  pull : ∀ i, ψ.pull (ratMap B.X (B.datum.root (P.matchRoot i))) =
    (P.multiplier i : ℚ)⁻¹ • ratMap A.X (A.datum.root i)

/-- The semisimple inverse and its common finite action. -/
def DiagramIsogenyStatement : Prop :=
  ∀ {D D' E A B : BasedDatum.{0,0,0}} (T : DiagramTorusMaps D D' E A B)
    (P : DiagramRootTable T), DiagramSemisimple A → DiagramSemisimple B →
    ∃ ψ : Isogeny A B, IsDiagramIsogeny P ψ ∧
      ∀ (Γ : Type u) [Group Γ] [Finite Γ] (a : Γ →* A.datum.Aut) (b : Γ →* B.datum.Aut),
        DiagramBasedActions P a b →
          ∃ σ : CommonAction ψ Γ, σ.first = a ∧ σ.second = b


end Langlands.Endoscopy.Weighted
