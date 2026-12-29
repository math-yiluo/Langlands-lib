# The maximal radical in the two standard integrals

In AGIKMS, Theorem 6.5.1, the comparison of the maximal and refined normalizations uses a single integration over the maximal radical. This module derives both flat tests of `UpperSeries.Images.Comparison` from standard integrals, with an explicit measure check on each Weyl quotient.

`StandardIntegral.Radical` records the inclusion of the maximal radical into the target radical, the pushforward to the quotient used by the standard integral, and the intertwining property of the inducing map along a continuous homomorphism. `ofPush` proves measurability from the Borel structures. `integral` starts with `StandardIntegral.realizes` at the identity, pulls back every smooth scalar test by the measure-preserving map, then applies `HasIntegral.map_of_comp`. Thus the integral is tested in the new inducing representation. `scaled` cancels a nonzero normalizing factor.

`Series.IntegralData.radical` uses the value of the actual continued operator on its convergence region. The inducing map on the target composed with the Weyl identification must equal the one on the source. `Convergence.flat` uses this result for the refined map, and for the maximal map it uses the normalized value at the identity. Applying both calculations on a neighborhood yields `Comparison.ofStandard`.

The two measures must have the indicated pushforwards of one Haar measure, and both lifts must have the specified representative. The hypotheses retain convergence of the two integrals, the two scalar identifications, the inducing maps, chamber coordinates and maximal regularity. This module does not infer those data from a packet parameter.
