import Langlands.GroupScheme.Lie.DimensionInduction
import Langlands.GroupScheme.Reductive.Semisimple
import Mathlib.Basic.Real.Basic

/-! # Uniform second-order point count for finite semisimple groups -/

open AlgebraicGeometry

universe u

namespace Langlands.GroupScheme

/-- For fixed Lie dimension the normalized order differs from one by at most
`C / q²`, uniformly in the finite field and the semisimple group. -/
def SemisimpleOrderEstimateStatement : Prop :=
  ∀ d : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ (k : Type u) [Field k] [Finite k] (G : GroupScheme (Spec (CommRingCat.of k)))
      [IsAffineHom G.X.hom], IsSemisimple G → Lie.dimension G = d →
        |(Nat.card (rationalPoints G) : ℝ) / (Nat.card k : ℝ) ^ d - 1| ≤
          C / (Nat.card k : ℝ) ^ 2

end Langlands.GroupScheme
