# Regular stable orbital matching on the split chart family

`Langlands.Shimura.KottwitzLocal.regularStableOrbitalMatchingOnSplit` proves
`RegularStableOrbitalMatchingOnSplitStatement` at universes `u`, `v`, `w` and
`uU`. This is the family formulation of the regular case of the local
matching used by Kottwitz in §5 of *On the λ-adic representations associated
to some simple Shimura varieties*, Invent. Math. 108 (1992), pp. 662–663.

The proof fixes a prime, a chart belonging to `ChartFamily.splitAbovePrime`,
an embedding, a positive degree, a test datum and a spherical base change.
Membership in that family gives `IsSplitAbovePrime E K p`, the splitting
hypothesis of `splitChartRegularStableOrbitalMatching`. Applying that theorem
with the same chart, embedding and test data gives
`RegularStableOrbitalMatchingIdentity B` by unfolding its definition.

The chartwise theorem is proved in
[KottwitzSplitChartRegularIdentity](KottwitzSplitChartRegularIdentity.md)
using the spherical base change fundamental lemma for general linear groups.
The family statement is defined in
[KottwitzRegularStableMatching](KottwitzRegularStableMatching.md).
