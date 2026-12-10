import Mathlib.Analysis.Complex.Circle
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-! # Character extension from a finite subgroup of a compact linear abelian group -/

set_option autoImplicit false

namespace Langlands.Archimedean

universe u v

/-- Every circle-valued character of a finite subgroup of a compact abelian topological
group with a faithful continuous action by units of a finite-dimensional real algebra
extends to a continuous circle-valued character of the whole group. -/
def FiniteSubgroupCharacterExtensionStatement : Prop :=
  ∀ (A : Type u) [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    (T : Type v) [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T] [CompactSpace T]
    (ι : T →* Aˣ), Continuous ι → Function.Injective ι →
      ∀ (F : Subgroup T) [Finite F] (χ : F →* Circle),
        ∃ ψ : T →ₜ* Circle, ψ.toMonoidHom.comp F.subtype = χ

end Langlands.Archimedean
