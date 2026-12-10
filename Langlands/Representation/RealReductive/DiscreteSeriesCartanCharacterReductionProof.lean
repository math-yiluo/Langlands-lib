import Langlands.Representation.RealReductive.DiscreteSeriesCartanCharacterReductionStatement

/-!
# The five parts of `DiscreteSeriesCartanCharacterStatement` imply it

`discreteSeriesCartanCharacterReduction` proves `DiscreteSeriesCartanCharacterReductionStatement`:
the statement is the conjunction of its five parts under their common hypotheses.
-/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **The five parts imply `DiscreteSeriesCartanCharacterStatement`**: each part, applied to the
common hypotheses, gives one conjunct. -/
theorem discreteSeriesCartanCharacterReduction (R : RealReductiveGroup 𝔸 G) :
    DiscreteSeriesCartanCharacterReductionStatement.{u, v, w} R := by
  intro ha ha₁ ha₂ hb₀ hb₁ hconn hR R₀ 𝔥 h𝔥 P hP μ hμ
  exact ⟨ha hconn 𝔥 h𝔥 P hP μ hμ, ha₁ hconn 𝔥 h𝔥 P hP μ hμ, ha₂ hconn 𝔥 h𝔥 P hP μ hμ,
    hb₀ hconn 𝔥 h𝔥 P hP μ hμ, hb₁ hconn 𝔥 h𝔥 P hP μ hμ⟩

end Langlands.RealReductive
