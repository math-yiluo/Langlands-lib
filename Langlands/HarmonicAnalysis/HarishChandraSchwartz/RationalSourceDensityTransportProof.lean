import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceDensityTransportReduction
import Langlands.Representation.Plancherel.DynamicCommonLeviScalarAdmissibleProof
import Langlands.Representation.Plancherel.SpecialCompactCommonLeviSplittingProof

/-! # The density transport of Lemme V.2.1 at a special-vertex compact

`rationalSourceDensityTransport` proves `RationalSourceDensityTransportStatement`: at a
special-vertex compact `K`, the density `μ(sω) = μ(ω)` of Waldspurger's Lemme V.2.1
(Remarque VII.2.4) is invariant under the compact Weyl lifts. It applies the reduction
`rationalSourceDensityTransport_of_commonLevi` to Waldspurger's IV.3 (1) for admissible
inducing representations of finite length (`conditionalDynamicCommonLeviScalarAdmissible`) and
to the common-Levi splitting of a special compact (`specialCompactSplitsAlong`). -/

universe u uV

namespace Langlands.HarishChandraSchwartz

/-- **Lemme V.2.1 / Remarque VII.2.4 (density part) at a special-vertex compact.** For a
compact Weyl lift `n` from `t` to `q` and an orbit point `x`, the density of the target index at
the transported point equals the density of `t` at `x`. -/
theorem rationalSourceDensityTransport : RationalSourceDensityTransportStatement.{u, uV} :=
  rationalSourceDensityTransport_of_commonLevi
    Langlands.Plancherel.conditionalDynamicCommonLeviScalarAdmissible
    Langlands.Plancherel.StandardIntertwining.CommonLeviSplitting.specialCompactSplitsAlong

end Langlands.HarishChandraSchwartz
