# Adelic comparison for joint orbital integrals

Let $x$ be regular semisimple in $\mathrm{GL}_r(K)$, with $r>0$ and $K$ a number field. The module adapts the local criterion in `KPTraceAdelicOrbit` to tests depending jointly on a finite family of places. The family has any finite index type and is embedded in the places of $K$.

`kpJointAdelicSplit` reindexes the first factor of `kpTraceAdelicSplit` by `piCongrLeftContinuousMulEquiv`. Its inverse gives the local evaluations in the chosen order and preserves every unselected coordinate in the second factor.

`kpJointOrbitProductsAt` describes two functions on the rational element's adelic centralizer quotient in determinant norm one. After pulling back along the norm splitting, each is the product of a joint function of the selected local centralizer cosets and a common function on the complementary factor of the conjugated matrix. The joint functions must have equal integrals for every product of regular, right invariant, sigma-finite measures. `kpJointOrbitProducts` uses the local images of $x$ for these centralizers.

`kpJointOrbitProducts.integral_eq` proves that the two adelic orbital integrals agree for each compatible geometric measure datum. Realize the local groups as closed subgroups and use the open maps to the quotients to obtain the required topology and sigma-finiteness. Regularity of $x$ makes the centralizers commutative, so their Haar measures are two-sided. Choose compatible local quotient measures, then apply `kpJointSplitOrbit`. It provides the same complementary integral in both cases, and the joint integrals agree by hypothesis. No cancellation by a potentially zero orbital integral is needed.
