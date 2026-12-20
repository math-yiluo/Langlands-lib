# Cancellation of the regular elliptic power terms

`ellipticPeriodRoots` consists of the ordinary support classes with regular elliptic power together with every root of a regular elliptic power in the covering support. This finite set is independent of the window. `ellipticPeriodBalance` sums the ordinary period at each such root minus the covering period at its power.

`ellipticPeriodBalance_eq` writes this as the sum of the selected ordinary periods minus $n$ times the sum of the selected covering periods. It uses `sum_ellipticRootsOver` for the second sum. Extending either sum to the union adds only zeros, by vanishing of the respective class kernels off the support.

The identity `outsideSplit_balance` partitions the two sums outside the split loci from `splitPeriod_balance`. It separates `ellipticPeriodBalance` from the difference of two remaining sums, with the same factor $n$ on the covering side. `ordinaryRemainderPeriod` omits the split classes with distinct eigenvalues and the roots of regular elliptic powers. `coverRemainderPeriod` omits regular split powers and regular elliptic powers. The disjointness needed for these partitions follows from irreducibility of the elliptic characteristic polynomial.

For a `kpJointSplitPair` satisfying `MatchesSplitScalar` at infinity and a compatible quotient measure, `tendsto_ellipticPeriodBalance` proves convergence to zero as compact windows eventually contain each quotient point along a countably generated filter. Choose a representative of each root class. Its power is regular elliptic, so `tendsto_ellipticPeriodDifference` applies. The fixed finite sum of these differences tends to zero.
