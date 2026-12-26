import Langlands.Stabilization.Descent.DescentAuxiliary
import Langlands.Stabilization.Descent.DescentExact
import Langlands.Stabilization.Descent.DescentVanishing

/-! # Vanishing of the geometric double average from local comparison and exactness -/

namespace Langlands.Stabilization.Descent

open Endoscopy.SimultaneousTransfer DescentDiagram

universe u v w t

/-- Reduction of VII.7.1 at an auxiliary set satisfying the comparison
hypotheses. The first implication covers the empty set of rational classes. -/
def DescentReductionStatement : Prop :=
  ∀ (D : Type u) [Fintype D] (U : D → Type u) [∀ d, Group (U d)] [∀ d, Fintype (U d)]
    (B : Tests.{v,w}) (Y : D → DescentTerm B) (I : Type u) [Group I] [TopologicalSpace I]
    [IsTopologicalGroup I] (ω ωH : I →* ℂˣ) (M V : Subgroup I)
    (L : ∀ d, DescentAuxiliary (Y d) ω ωH M V (U d)),
    (IsEmpty D → descentAverage (fun d => (L d).summand) = 0) ∧
    ∀ (A : Type u) [CommGroup A] [Fintype A] (e : D ≃ A)
      (Q₁ Q₂ Q₃ Q : Type u) [CommGroup Q₁] [CommGroup Q₂] [CommGroup Q₃] [CommGroup Q]
      [TopologicalSpace Q₁] [TopologicalSpace Q₂] [TopologicalSpace Q₃] [TopologicalSpace Q]
      [IsTopologicalGroup Q₁] [IsTopologicalGroup Q₂] [IsTopologicalGroup Q₃] [IsTopologicalGroup Q]
      [SigmaCompactSpace (Q₁ × Q₂ × Q₃)] [T2Space Q] [BaireSpace Q]
      (R : DescentDiagram Q₁ Q₂ Q₃) (a : Q₁ →ₜ* Q) (b : Q₂ →ₜ* Q) (c : Q₃ →ₜ* Q)
      (X : Type t) (cls : X → A) (triple : X → Q₁ × Q₂ × Q₃) (r : D → X)
      (ω₁ : Q₁ →ₜ* ℂˣ) (ω₂ : Q₂ →ₜ* ℂˣ) (W : Type u) (base : DescentTerm B),
    (∀ x ∈ M, ω x = ωH x) → IsOpen ((M ⊔ V : Subgroup I) : Set I) →
    R.ExactDescent a b c cls triple → IsOpen (imageGroup a b c : Set Q) →
    (∀ d, cls (r d) = e d) → base.M.Determines →
    (ω = ωH → R.Compatible ω₁ ω₂ 1 ∧ ∃ C : ∀ d, (Y d).Comparison W base,
      (∀ d, ω₁ (triple (r d)).1 = (C d).i * (C d).outside.i) ∧
      (∀ d, ω₂ (triple (r d)).2.1 = (C d).g * (C d).outside.g)) →
    ∀ (P J : Type u) (dual : P → (Q →ₜ* ℂˣ)) (p : J → P),
    Function.Surjective dual →
    (∀ z, (dual z).toMonoidHom.comp a.toMonoidHom = ω₁.toMonoidHom →
      (dual z).toMonoidHom.comp b.toMonoidHom = ω₂.toMonoidHom →
      (dual z).toMonoidHom.comp c.toMonoidHom = 1 → z ∈ Set.range p) →
    (descentAverage (fun d => (L d).summand) ≠ 0 →
      ω = ωH ∧ (∀ d u, (L d).summand u = base.value) ∧ ∃ j,
      (dual (p j)).toMonoidHom.comp a.toMonoidHom = ω₁.toMonoidHom ∧
      (dual (p j)).toMonoidHom.comp b.toMonoidHom = ω₂.toMonoidHom ∧
      (dual (p j)).toMonoidHom.comp c.toMonoidHom = 1) ∧
    (IsEmpty J → descentAverage (fun d => (L d).summand) = 0)

end Langlands.Stabilization.Descent
