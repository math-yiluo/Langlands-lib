# One split class with a finite sum of local weights

For an ordered regular split pair $s$, `splitClassPeriod` integrates its rational class kernel over the given window. The order is used to name a representative. There is no averaging over the two orders in this one-class formula.

`weightedSplitOrbitIntegral_joint` expresses the weighted orbital integral as a sum indexed by the infinite places and a finite set $S$ of finite places. The finite support theorem `finite_placeSplitOrbitIntegral` gives a single finite set of places for the translated weights and the test, valid for all $s$. Take $S$ to contain its finite places. Mapping the joint indices into the place type then includes the whole support, so enlarging the sum does not change it.

With compatible measures on the rational, diagonal and rational diagonal quotients, `splitClassPeriod_affine` applies the ordinary class periodization formula and `integral_splitOrbitSeries`. On the translated cutoff, for sufficiently large real $R$, the result is the split degree factor times twice $R$ times the ordinary orbital integral minus the split degree factor times the finite sum of weighted orbital integrals. The threshold for $R$ may depend on the pair. The lower bound on $S$ is uniform in the pair.
