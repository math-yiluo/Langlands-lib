# Uniform choice of test places for the product trace

`kpPacketProductTrace` proves `KPPacketProductTraceStatement`. Choose $S_0$ as a finite exceptional set for `kpCommonSphericalModels` applied to the original summand. For $S\supseteq S_0$ and a summand $X$ sharing the specified components off $S$, use `kpGenuineArchimedeanFactor` to choose an irreducible archimedean subspace with a common finite level. This choice precedes the local test data.

Embed the selected places into the full place set by the finite summand injection. Each inverse local equivalence is continuous since the forward equivalence is open. `kpFactorApply` identifies the twisted adelic embedding with this inverse followed by the original local embedding. Consequently the given isotypy at each selected place applies to the embedding required by `kpSummandProductTrace`.

Apply that result to the chosen archimedean subspace. At an unselected finite place, membership in $S_0$ would force membership in $S$, so the common model gives the required spherical line, openness and compactness. At infinite places there is no such hypothesis. The resulting trace identity and nonvanishing are exactly those for the stated outside projection and selected test operators.
