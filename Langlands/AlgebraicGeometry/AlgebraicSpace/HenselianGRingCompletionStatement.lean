import Langlands.AlgebraicGeometry.PointTopology.HenselianEtalePointStatement
import Langlands.CommutativeAlgebra.RegularRingMaps
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Topology.MetricSpace.Ultra.Basic

/-!
# Henselian fields with a G-ring valuation ring are algebraically closed in their completion

The second case of Conrad's remark after Corollary 5.12 (printed p.20): a non-archimedean
henselian valued field whose valuation ring is excellent is algebraically closed in its
completion. The statement assumes only the G-ring part of excellence.
-/

noncomputable section

universe u

open Langlands.AlgebraicGeometry.PointTopology (IsHenselianValuedField)
open Langlands.CommutativeAlgebra (IsGRing)

namespace Langlands.AlgebraicGeometry.AlgebraicSpace

/-- The excellent-valuation-ring case of Conrad's remark after Corollary 5.12 (printed
p.20): let `K` be a non-archimedean henselian valued field whose valuation ring `O`, the
closed unit ball, is a G-ring. Then `K` is algebraically closed in its completion. An
excellent ring is a G-ring by definition. -/
def HenselianGRingAlgebraicallyClosedInCompletionStatement : Prop :=
  ∀ (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K] (O : Subring K),
    (∀ x : K, x ∈ O ↔ ‖x‖ ≤ 1) → IsHenselianValuedField K → IsGRing O →
      algebraicClosure K (UniformSpace.Completion K) = ⊥

end Langlands.AlgebraicGeometry.AlgebraicSpace
