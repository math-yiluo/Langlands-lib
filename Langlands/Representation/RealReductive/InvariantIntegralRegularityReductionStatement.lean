import Langlands.Representation.RealReductive.RegularOrbitalWeightIntegrableStatement
import Langlands.Representation.RealReductive.CompactCartanInvariantIntegralStatement
import Langlands.Representation.RealReductive.ParametricCompactCartanInvariantIntegralStatement
import Langlands.Representation.RealReductive.ConstantTermContinuityStatement
import Langlands.Representation.RealReductive.InvariantIntegralLeviReductionStatement

/-!
# Reduction of the regularity of the invariant integral to its analytic inputs

The regularity of Harish-Chandra's invariant integral (`InvariantIntegralRegularityStatement`,
S14.3 of the design note `notes/representation/real-reductive-groups-design.md`) follows from
five analytic inputs: the convergence of the orbital integrals of the weight `Ξ (1 + σ)^{-r}`
at regular elements, the regularity of the invariant integral on a compact Cartan subgroup for
a single Schwartz function and for smooth families of them,
the continuity of the constant term of the `K`-conjugation average, and the reduction formula
of the invariant integral to a Levi factor.
-/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

/-- **Reduction of S14.3 to its analytic inputs** (Wallach 1988, 7.4.6 and 7.4.8–7.4.10,
printed pp. 247–250): if every linear real reductive group satisfies the convergence of the
orbital integrals of the weight `Ξ (1 + σ)^{-r}` at regular elements
(`RegularOrbitalWeightIntegrableStatement`), the regularity of the invariant integral on
compact Cartan subgroups (`CompactCartanInvariantIntegralStatement`) and its form for smooth
families of Schwartz functions (`ParametricCompactCartanInvariantIntegralStatement`), the
continuity of the
constant term of the `K`-conjugation average (`ConstantTermContinuityStatement`) and the
reduction of the invariant integral to the Levi factor of a cuspidal parabolic pair
(`InvariantIntegralLeviReductionStatement`), then the regularity statement
`InvariantIntegralRegularityStatement` holds. -/
def InvariantIntegralRegularityReductionStatement : Prop :=
  (∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G),
    RegularOrbitalWeightIntegrableStatement R) →
  CompactCartanInvariantIntegralStatement.{u, v} →
  ParametricCompactCartanInvariantIntegralStatement.{u, v} →
  ConstantTermContinuityStatement.{u, v} →
  InvariantIntegralLeviReductionStatement.{u, v} →
  InvariantIntegralRegularityStatement.{u, v}

end Langlands.RealReductive
