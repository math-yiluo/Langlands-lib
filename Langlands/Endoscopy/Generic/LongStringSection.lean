import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Field

/-! # Local conjugacy for a Jordan block of codimension at most one -/

open scoped Topology
namespace Langlands.Endoscopy.Generic
open Filter

/-- A matrix intertwining a nearby bounded-index nilpotent with the base point,
tending to the identity at the base point. -/
def LongStringSectionStatement : Prop :=
  ∀ {F : Type} [Field F] [TopologicalSpace F] [IsTopologicalDivisionRing F] [T2Space F]
    {ι : Type} [Fintype ι] [DecidableEq ι] (n : ℕ) (X : Matrix ι ι F),
    Fintype.card ι ≤ n + 2 → X ^ (n+1) = 0 → X ^ n ≠ 0 →
    ∃ P : Matrix ι ι F → Matrix ι ι F, Tendsto P (𝓝 X) (𝓝 1) ∧
      ∀ᶠ Y in 𝓝 X, Y ^ (n+1) = 0 → Y * P Y = P Y * X

end Langlands.Endoscopy.Generic
