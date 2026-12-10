import Langlands.Representation.Archimedean.GKCompositionSeries
import Langlands.Representation.RealReductive.HarishChandraModule
import Langlands.Representation.Unitary.DiscretePart

/-! # Finite orthogonal decomposition of a unitary Hilbert representation -/

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.Analysis (IsIrreducibleSubrepresentation)
open Langlands.Archimedean (GKStableSubspaces linearRepresentation)

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

/-- An admissible unitary representation whose Harish-Chandra submodules satisfy the
 descending chain condition is the algebraic sum of finitely many pairwise orthogonal
 closed irreducible invariant subspaces. -/
def UnitaryFiniteLengthDecompositionStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G) (π : HilbertRepresentation.{v, w} G)
    (ρ : Representation ℂ R.maximalCompact (harishChandraSpace R π.toFrechet))
    (dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π.toFrechet)),
    π.IsUnitary → IsAdmissibleLC π.toFrechet.action R.maximalCompact →
    IsHarishChandraModuleOf R π.toFrechet ρ dπ → WellFoundedLT (GKStableSubspaces ρ dπ) →
    ∃ (n : ℕ) (W : Fin n → Submodule ℂ π.Space),
      (∀ i, IsIrreducibleSubrepresentation (linearRepresentation π.action) (W i)) ∧
      Pairwise (fun i j => W i ⟂ W j) ∧ (⨆ i, W i) = ⊤

end Langlands.RealReductive
