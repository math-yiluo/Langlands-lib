import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.LocallyClosed

/-! # A section through a point in a finite union of orbits -/

namespace Langlands.Endoscopy.Tempered
open MulAction

universe g y

/-- A finite orbit cover of the closure supplies local closedness and a
choice of orbit representatives continuous at the given point. -/
def FiniteOrbitSectionStatement : Prop :=
  ∀ (G : Type g) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [FirstCountableTopology G] [SigmaCompactSpace G]
    {Y : Type y} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
    [MulAction G Y] [ContinuousSMul G Y] (x : Y) (s : Finset Y),
    closure (orbit G x) ⊆ ⋃ y ∈ s, orbit G y →
    IsLocallyClosed (orbit G x) ∧
      ∃ a : Y → G, a x = 1 ∧ ContinuousAt a x ∧
        (∀ y ∈ orbit G x, a y • x = y) ∧ ∀ y ∉ orbit G x, a y = 1

end Langlands.Endoscopy.Tempered
