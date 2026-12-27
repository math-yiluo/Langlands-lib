import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Algebra.Group.Pointwise

/-! # Independence of incidence from the contracting square ray -/

namespace Langlands.Endoscopy.Generic
universe f g y

/-- For a square-stable orbit the incidence relation along any contracting
square ray is the one obtained by allowing all nonzero scalars of norm at most one. -/
def SquareRayIncidenceStatement : Prop :=
  ∀ {F : Type f} [NontriviallyNormedField F] [ProperSpace F] {G : Type g} [Group G]
    {Y : Type y} [AddCommGroup Y] [Module F Y] [TopologicalSpace Y] [ContinuousSMul F Y]
    [MulAction G Y] [ContinuousConstSMul G Y] [SMulCommClass G F Y]
    (x X : Y) (s : Fˣ), (∀ u : Fˣ, ∃ g : G, (u ^ 2) • (g • x) = x) → ‖(s : F)‖ < 1 →
    (x ∈ closure (Set.range (fun p : ℕ × G => (s ^ 2) ^ p.1 • (p.2⁻¹ • X))) ↔
     x ∈ closure (Set.range (fun p : {u : Fˣ // ‖(u : F)‖ ≤ 1} × G =>
       (p.1.val ^ 2) • (p.2⁻¹ • X))))

end Langlands.Endoscopy.Generic
