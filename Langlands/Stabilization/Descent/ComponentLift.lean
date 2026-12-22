import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Divisible

/-! # Lifting to the identity components of the fixed centres -/

noncomputable section

namespace Langlands.Stabilization.Descent

/-- A relative centre map with two projections, together with lifts to the
identity components on the kernel of the first projection. `H` and `L` model
full local fixed centres and `H₀`, `L₀` their identity components. -/
structure ComponentDiagram (V : Type*) where
  X : Type
  [source : CommGroup X]
  U : Type
  [firstTarget : CommGroup U]
  Z : Type
  [globalComponent : CommGroup Z]
  H : V → Type
  [localGroup : ∀ v, CommGroup (H v)]
  H₀ : ∀ v, Subgroup (H v)
  L : ∀ v, Subgroup (H v)
  L₀ : ∀ v, Subgroup (H v)
  le_fixed : ∀ v, L₀ v ≤ H₀ v
  le_full : ∀ v, L₀ v ≤ L v
  first : X →* U
  second : X →* ∀ v, H v ⧸ L v
  cover : Z →* X
  loc : Z →* ∀ v, H₀ v
  kernel : cover.range ≤ first.ker
  commute : ∀ z v, second (cover z) v = QuotientGroup.mk (loc z v : H v)

attribute [instance] ComponentDiagram.source ComponentDiagram.firstTarget
  ComponentDiagram.globalComponent ComponentDiagram.localGroup

/-- The product of diagonal localization and the local inclusions in (27). -/
def ComponentDiagram.assemble {V : Type*} (c : ComponentDiagram V) :
    (c.Z × (∀ v, c.L₀ v)) →* ∀ v, c.H₀ v :=
  MonoidHom.pi fun v =>
    (((Pi.evalMonoidHom (fun i => c.H₀ i) v).comp c.loc).comp (MonoidHom.fst _ _)) *
    (((Subgroup.inclusion (c.le_fixed v)).comp
      (Pi.evalMonoidHom (fun i => c.L₀ i) v)).comp (MonoidHom.snd _ _))

/-- The surjectivity used in MW VI.6.10 (27) and after (29), in terms of
finite component indices and divisibility of the connected torus points. -/
def ComponentLiftStatement : Prop :=
  ∀ {V : Type*} [Fintype V] (c : ComponentDiagram V),
    Function.Surjective (c.first.prod c.second) →
    c.cover.range.relIndex c.first.ker ≠ 0 →
    (∀ v, (c.L₀ v).relIndex (c.L v) ≠ 0) →
    (∀ v, RootableBy (c.H₀ v) ℕ) →
    Function.Surjective c.assemble

end Langlands.Stabilization.Descent
