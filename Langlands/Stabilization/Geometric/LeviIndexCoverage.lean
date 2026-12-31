import Langlands.Stabilization.Geometric.FrameInnerChange
import Langlands.Stabilization.Geometric.LeviRegularConjugacy

/-! # Occurrence of ambient components in a Levi embedding -/

noncomputable section
open Langlands.GroupScheme
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u
namespace Langlands.Stabilization.Geometric

/-- Every component carrying a rational point geometrically conjugate to a
strongly regular Levi image occurs in the Levi embedding. -/
def LeviIndexCoverageStatement : Prop :=
  FrameInnerChangeStatement.{u} → LeviRegularConjugacyStatement.{u} →
  ∀ {k : Type u} [Field k] [CharZero k] {M G : MultipleGroup k}, G.IsK →
    ∀ (m : LeviEmbedding M G) (i : M.Index) (x : (M.component i).points),
      (G.component (m.index i)).StronglyRegular (rationalPoints.map (m.map i) x) →
      ∀ (j : G.Index) (y : (G.component j).points),
        G.GeometricallyConjugate (i := m.index i) (j := j)
          (rationalPoints.map (m.map i) x) y → j ∈ Set.range m.index

end Langlands.Stabilization.Geometric
