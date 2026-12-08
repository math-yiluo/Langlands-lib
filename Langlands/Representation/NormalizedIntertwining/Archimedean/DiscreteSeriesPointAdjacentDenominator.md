# Denominators in the parameter difference for adjacent discrete series swaps

For an adjacent transposition of positions \(i\) and \(j=i+1\), the normalizing numerator consists of one reciprocal local factor at \(1+s_i-s_j\). The normalization of an unnormalized presentation whose denominator is \(f(s_i-s_j)\) therefore has an entire denominator in the same difference.

`exists_normalized_adjacentPresentation_of_den` uses the nonvanishing of the normalizing numerator at the origin and the density of the regular locus of the unnormalized presentation to find a point at which the product denominator is nonzero.

`discreteSeriesAdjacentRootPresentation_complex` applies this construction over \(\mathbb C\). A parameter consisting of one complex character implies that its block has size one. The complex rank-one chart then supplies an unnormalized denominator given by a shifted reciprocal Gamma function. The block parameters are discrete, so the normalizing numerator is nonzero at the origin by the tempered local factor bound. These adjacent presentations provide the inversion factors used in the discrete series diagram of Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*, §I.8, pp. 633–638.
