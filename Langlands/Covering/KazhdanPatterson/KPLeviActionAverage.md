# Factorization of Levi action averages

For a norm preserving representation with strongly measurable orbits, `blockActionAverage` integrates each orbit against a finite measure using `integratedIsometricAction` with weight one. The measure need not be normalized. `blockActionAverage.prod` applies Fubini to the pushforward of a product measure under $(a,b)\mapsto p(a)q(b)$. The average equals the composition of the two averages in the indicated order.

Fix a subgroup action obtained by restriction along a homomorphism $j$. An average over elements of the image of $j$ commutes with every bounded intertwiner for that action. An average over elements centralizing the image commutes with the action itself. Both assertions follow by passing a bounded operator through the Bochner integral.

`blockActionAverage.factors_pi` treats a homomorphism from a finite product of groups with independent finite measures. If the selected coordinate maps into the image of $j$ and the complementary product centralizes it, then the average satisfies `FactorsForAction`. The proof uses `measurePreserving_piFinSuccAbove` to separate that coordinate, decomposes the tuple as a product, and applies the two observations above.

For mutually commuting subgroup actions, `blockActionAverage.compactBlockTest` allows an additional independent average centralizing every subgroup. If the full average is nonzero and compact, its separate factorizations supply `HasCompactBlockTest` by `HasCompactBlockTest.of_factors`. This is an internal criterion for constructing the operator used to detect finite cyclic coefficients.
