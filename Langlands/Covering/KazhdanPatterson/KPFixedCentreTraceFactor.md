# Factoring the trace with one scalar for all local levels

`kpTestPatch` replaces the factors of a background family on a finite set $D$. `HasKPTraceValue.patch` applies the finite change law to a family indexed by the subtype of places in $D$. `HasKPTraceValue.unique` uses independence of the representative to give uniqueness of the trace for fixed factors, central character and central Haar measure.

Let the global representation act by isometries with continuous orbits, trivially on the prescribed central subgroup, and suppose the restricted product maps continuously onto the global group. At each place in $D$ suppose occurrences of an irreducible admissible representation $\rho_i$ separate operators. Use two-sided Haar measures on the global group and the groups at these places. Assume trace-class realizations for the fixed outside factors together with full level factors on $D$ for every tuple of compact open subgroups inside a given tuple of open subgroups.

`exists_kpTraceFactor` gives a single scalar $c$ such that replacing the factors on $D$ by full central averages of arbitrary Schwartz–Bruhat functions $a_i$ gives a trace-class realization of trace
\[
 c \prod_{i\in D}\Theta_{\rho_i}(a_i).
\]
To prove this choose reference tests with all local characters nonzero, using `CharacterSeparation.exists_distribution_ne_zero`. For each tuple of tests choose a common level with these reference tests at each place by `commonCompactOpenBiInvariance`. Apply `isKPTraceChange_corner` and `HasKPTraceValue.patch` twice to the same level realization. Both products have the same scalar, the level trace divided by the product of fixed-vector dimensions. Comparing the reference realizations by uniqueness and cancelling the nonzero product of reference traces makes this scalar independent of the tuple. The argument allows a zero scalar and gives no formula for the contribution from the unchanged places.
