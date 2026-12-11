import Langlands.Representation.RealReductive.RegularOrbitalWeightIntegrableStatement
import Langlands.Representation.RealReductive.CompactCartanInvariantIntegralStatement
import Langlands.Representation.RealReductive.ParametricCompactCartanInvariantIntegralStatement
import Langlands.Representation.RealReductive.ConstantTermContinuityStatement
import Langlands.Representation.RealReductive.InvariantIntegralLeviReductionStatement
import Langlands.Representation.RealReductive.InvariantIntegralJumpRelationStatement
import Langlands.Representation.RealReductive.InvariantIntegralExtensionRankOneStatement

/-!
# Reduction of the rank-one smooth extension of the invariant integral to its analytic inputs

The smooth extension of Harish-Chandra's invariant integral in split rank at most one
(`InvariantIntegralExtensionRankOneStatement`, the rank-one form of S14.4 of the design note
`notes/representation/real-reductive-groups-design.md`) follows from the same six analytic
inputs as the general statement, each in its general form.
-/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

/-- **Reduction of the rank-one form of S14.4 to its analytic inputs** (Knapp 1986, §XI.4,
printed pp. 402–403; Bouaziz 1994, condition I3, printed p. 580, and Théorème 3.3.1, printed
p. 582): if every linear real reductive group satisfies
`RegularOrbitalWeightIntegrableStatement`, and the statements
`CompactCartanInvariantIntegralStatement`, `ParametricCompactCartanInvariantIntegralStatement`,
`ConstantTermContinuityStatement`, `InvariantIntegralLeviReductionStatement` and
`InvariantIntegralJumpRelationStatement` hold, then `InvariantIntegralExtensionRankOneStatement`
holds. The inputs are the general ones. -/
def InvariantIntegralExtensionRankOneReductionStatement : Prop :=
  (∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G),
    RegularOrbitalWeightIntegrableStatement R) →
  CompactCartanInvariantIntegralStatement.{u, v} →
  ParametricCompactCartanInvariantIntegralStatement.{u, v} →
  ConstantTermContinuityStatement.{u, v} →
  InvariantIntegralLeviReductionStatement.{u, v} →
  InvariantIntegralJumpRelationStatement.{u, v} →
  InvariantIntegralExtensionRankOneStatement.{u, v}

end Langlands.RealReductive
