import Langlands.Representation.Smooth.Definitions
import Mathlib.Analysis.Complex.Basic

/-! # Admissible representations have at most countable dimension -/

namespace Langlands

universe u v

/-- An admissible complex representation of a first-countable, Hausdorff, locally compact,
totally disconnected topological group has at most countable algebraic dimension. -/
def AdmissibleCountableDimensionStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [FirstCountableTopology G]
    {V : Type v} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V),
    IsAdmissible ρ → Module.rank ℂ V ≤ Cardinal.aleph0

end Langlands
