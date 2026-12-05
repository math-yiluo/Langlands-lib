# Stable orbital matching on the split chart family

`ChartFamily.splitAbovePrime σ n` uses `IsSplitAbovePrime E K p` from
[KottwitzSplitChartMatchingStatement](KottwitzSplitChartMatchingStatement.md) as its
membership predicate. It contains every unramified chart of rank `n` at a rational prime
where each place of `E` above that prime splits in `K`.

`stableOrbitalMatchingOn_splitAbovePrime_of_splitChart` expresses Kottwitz's signed stable
orbital identity at these charts in the family formulation of
[KottwitzChartStableMatching](KottwitzChartStableMatching.md). Given
`SplitChartStableOrbitalMatchingStatement`, the proof takes a chart in the family and applies
the identity using membership for the splitting hypothesis. The embedding, positive
Frobenius power, test datum and spherical base change are the ones supplied by
`StableOrbitalMatchingOn`. The resulting identity is `StableOrbitalMatchingIdentity`, as in
Kottwitz, *On the λ-adic representations associated to some simple Shimura varieties*,
Invent. Math. 108 (1992), §5, pp. 662–663.
