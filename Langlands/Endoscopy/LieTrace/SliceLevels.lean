import Langlands.Endoscopy.LieTrace.CosetDescent
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.LinearAlgebra.Projection

/-! # Compact open levels adapted to a transverse slice -/

namespace Langlands.Endoscopy.LieTrace
open Module Filter
open scoped _root_.Topology
universe u v

/-- The enlargement required to conjugate a level to an overgroup of itself
can be covered by finitely many translates along the tangent subspace. -/
def SliceLevelsStatement : Prop :=
  ∀ {F : Type u} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
    {V : Type v} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [TopologicalSpace V] [IsModuleTopology F V] (t : F),
    Tendsto (fun n : ℕ => t ^ n) atTop (𝓝 0) →
    ∀ (T W : Submodule F V), IsCompl T W →
      ∀ (b : Basis (Fin (finrank F W)) F W) (m : Fin (finrank F W) → ℕ)
        (g : V ≃ₗ[F] V), (∀ x ∈ T, g.symm x ∈ T) →
        (∀ i, g.symm (b i : V) = t ^ m i • (b i : V)) →
        ∀ L : CosetLevel V, ∃ (M E E' : CosetLevel V) (s : Finset T),
          M.group ≤ L.group ∧ M.group ≤ E.group ∧ M.group ≤ E'.group ∧
          g '' (E.group : Set V) = E'.group ∧
          ∀ x ∈ E.group, ∃ y ∈ s, (y : V) - x ∈ M.group

end Langlands.Endoscopy.LieTrace
