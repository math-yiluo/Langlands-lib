import Langlands.Representation.RealReductive.RegularOrbitalWeightIntegrableStatement
import Langlands.Representation.RealReductive.CompactCartanInvariantIntegralStatement
import Langlands.Representation.RealReductive.ParametricCompactCartanInvariantIntegralStatement
import Langlands.Representation.RealReductive.ConstantTermContinuityStatement
import Langlands.Representation.RealReductive.InvariantIntegralLeviReductionStatement
import Langlands.Representation.RealReductive.InvariantIntegralRegularityRankOneStatement

/-!
# Reduction of the rank-one regularity of the invariant integral to its analytic inputs

The regularity of Harish-Chandra's invariant integral in split rank at most one
(`InvariantIntegralRegularityRankOneStatement`, the rank-one form of S14.3 of the design note
`notes/representation/real-reductive-groups-design.md`) follows from the same five analytic
inputs as the general statement, each in its general form.
-/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

/-- **Reduction of the rank-one form of S14.3 to its analytic inputs** (Wallach 1988, 7.4.6
and 7.4.8–7.4.10, printed pp. 247–250): if every linear real reductive group satisfies
`RegularOrbitalWeightIntegrableStatement`, and the statements
`CompactCartanInvariantIntegralStatement`, `ParametricCompactCartanInvariantIntegralStatement`,
`ConstantTermContinuityStatement` and `InvariantIntegralLeviReductionStatement` hold, then
`InvariantIntegralRegularityRankOneStatement` holds. The inputs are the general ones: the
Levi factors and compact Cartan subgroups to which they are applied need not have split rank
at most one. -/
def InvariantIntegralRegularityRankOneReductionStatement : Prop :=
  (∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G),
    RegularOrbitalWeightIntegrableStatement R) →
  CompactCartanInvariantIntegralStatement.{u, v} →
  ParametricCompactCartanInvariantIntegralStatement.{u, v} →
  ConstantTermContinuityStatement.{u, v} →
  InvariantIntegralLeviReductionStatement.{u, v} →
  InvariantIntegralRegularityRankOneStatement.{u, v}

end Langlands.RealReductive
