# Stabilizers and Haar measures at a finite Levi inclusion

The comparison of induced terms in Arthur, *A stable trace formula I. General expansions*, §10, pp. 139–140 motivates this local calculation. It derives the stabilizer identification needed in `Parabolic.Common` from `LeviCoordinates.centralizer_map_eq` and the topology of the parabolic chart.

Work at a finite place with identity twists. Take regular points $p,r$ in the local test data, with $j(p)=r$ in the chart, and suppose both admit `RegularModel`s. The ordinary stabilizer is the centralizer for the identity twist. Thus `map_stabilizer` identifies the image of the full Levi stabilizer under the inclusion $i$ with the ambient stabilizer. This step allows a general chart origin.

For origin $1$, the chart map is $j=i$. Restricting the chart's closed embedding on the product with the radical to the slice with radical coordinate $1$ detects continuity of maps into the Levi. This proves continuity of the inverse to the induced stabilizer equivalence. The forward map of `stabilizerIso` is the restriction of $i$.

Let the measures come from the given orbital inputs, the chart's radical Haar measure and a chosen Haar measure on the ambient compact subgroup. `Iwasawa` requires that multiplication $(m,u,k)\mapsto i(m)uk$ push their product to the ambient group Haar measure. `SameHaar` requires that `stabilizerIso` push the Levi stabilizer measure to the ambient stabilizer measure. `common` uses these two equalities to construct the comparison data. Conversely every identification in `Parabolic.Common` acts by the same inclusion, so agrees with `stabilizerIso` by extensionality. This proves `common_iff`. The two equalities of measures remain normalization hypotheses.
