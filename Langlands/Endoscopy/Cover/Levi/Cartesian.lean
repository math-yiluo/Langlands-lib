import Langlands.GroupTheory.ExtensionPullback
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Algebra.Group.Extension

/-! # The cartesian square of a lift of topological extensions -/

namespace Langlands.Endoscopy.Cover

open Langlands.GroupTheory

/-- Kaletha, Fact 5.1.2(1), in short exact sequences of topological groups.
The kernel is fixed pointwise. Pullback coordinates are ordered as the target
extension and the source base. -/
def CartesianLiftStatement : Prop :=
  ∀ {A E B E' B' : Type*} [Group A] [Group E] [Group B] [Group E'] [Group B']
    [TopologicalSpace A] [TopologicalSpace E] [TopologicalSpace B]
    [TopologicalSpace E'] [TopologicalSpace B']
    [IsTopologicalGroup E] [IsTopologicalGroup E']
    (i : A →* E) (p : E →* B) (i' : A →* E') (p' : E' →* B')
    (_ : TopologicalGroup.IsSES i p) (_ : TopologicalGroup.IsSES i' p')
    (f : B →ₜ* B') (g : E →ₜ* E')
    (_ : g.toMonoidHom.comp i = i') (_ : p'.comp g.toMonoidHom = f.toMonoidHom.comp p),
    ∃! e : E ≃ₜ* Pullback p' f.toMonoidHom,
      (∀ x, (e x).val.1 = g x ∧ (e x).val.2 = p x) ∧
      ∀ a, (e (i a)).val = (i' a, 1)

end Langlands.Endoscopy.Cover
