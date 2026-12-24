import Langlands.Endoscopy.Classification.LocalIntertwining
import Langlands.Endoscopy.GenericIntertwining.FullOrthogonalLeviParameter

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification ClassicalTits EvenOrthogonal.MatrixModel
open scoped Classical Langlands.PadicField.CanonicalLocalField ClassicalTits.Even.PadicFull

universe u g

/-- On the full even orthogonal parabolic the component character reads only the
residual projection. An essential wing has trivial residual group. -/
def EvenParabolicSignStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {m : ℕ} {d : F.Carrierˣ}
    (G H : LocalGroup.{g}) {M : Type g} [Group M] [TopologicalSpace M]
    (P : ParabolicModel G.X (M × H.X)) (e : G.X ≃* Even.fullPoints m d),
    (∀ z, z ∈ G.identity ↔ e z ∈ Even.special m d) →
    ∀ (s : EvenOrthogonal.StandardFlag m d) (hp : ∀ t : P.P, e t.val ∈ Even.fullP s),
    ((s.wing ≠ none ∧ s.cuts.last ≠ m ∧ Subsingleton H.X) ∨
      ((s.wing = none ∨ s.cuts.last = m) ∧
        ∃ (i : H.X ≃* Even.fullPoints (m - s.cuts.last) d)
          (α : (s.cuts.Blocks F.Carrier × Even.fullPoints (m - s.cuts.last) d) →* Even.fullM s),
          (∀ h, h ∈ H.identity ↔ i h ∈ Even.special (m - s.cuts.last) d) ∧
          IsFullBlockLeviProduct F s α ∧
          ∀ t : P.P, ∃ a, (Even.fullParabolicStatement F m d s).1.projection ⟨e t.val, hp t⟩ =
            α (a, i (P.project t).2))) →
    (∃ χ : G.X →* ℂˣ, ∀ z, (χ z : ℂ) = if z ∈ G.identity then 1 else -1) ∧
      ∀ χ : G.X →* ℂˣ, (∀ z, (χ z : ℂ) = if z ∈ G.identity then 1 else -1) →
        IsOpen (χ.ker : Set G.X) ∧
          ∀ t : P.P, (χ t.val : ℂ) = if (P.project t).2 ∈ H.identity then 1 else -1

end Langlands.Endoscopy.Tempered
