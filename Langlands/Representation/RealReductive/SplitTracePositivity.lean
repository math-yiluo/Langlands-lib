import Langlands.Representation.RealReductive.Parabolic
import Langlands.Representation.RealReductive.PolarFactors

/-! # Positivity of the trace form on a split part -/

namespace Langlands.RealReductive

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

namespace ParabolicPair

variable (P : ParabolicPair R)

/-- The trace form is positive on the nonzero elements of `𝔞`, which are `†`-fixed. -/
theorem traceForm_self_pos_of_mem {H : 𝔸} (hH : H ∈ P.splitPart) (h0 : H ≠ 0) :
    0 < traceForm H H := by
  have h := involutionTraceForm_self_pos R.dagger_isPositive h0
  rw [involutionTraceForm_apply, P.dagger_eq H hH] at h
  have e : regularTrace 𝔸 (H * H) = traceForm H H := rfl
  linarith

end ParabolicPair

end Langlands.RealReductive
