# Opposite Borel Jacquet weights in admissible representations

Let $A$ be a smooth admissible complex representation of $\mathrm{GL}_{r+1}(F)$ over a $p$-adic field, and fix a nonzero field element with multiplicative valuation less than one. `kpJacquetCount` is the dimension of the simultaneous generalized weight space in the integral diagonal invariants of the normalized Borel Jacquet module. `kpJacquetCount_eq` identifies it with the count in `borelJacquetMultiset`.

For a tuple whose complex norms are weakly decreasing, `kpJacquetCount_vanish_of_spherical_zero` proves that this count vanishes if there are no spherical vectors. The argument allows reducible representations.

* `kpJacquetCount_add` combines exactness of normalized Jacquet modules with `finrank_torusWeightSpace_exact` to prove additivity for a subrepresentation and its quotient.
* `kpJacquetCount_vanish_of_level_zero` applies the regular-cell contraction to a strictly decreasing weight. Surjectivity of the fixed Jacquet map and `kpCellBorelEquiv` force all such counts to vanish if the space fixed by the subgroup of diagonal reduction is zero.
* Apply `kpFixedLevelInduction` at this subgroup. The irreducible case follows from `WeylJacquet.spherical_of_opposite_borelJacquet_weight`. For extensions use additivity of both spherical fixed dimension and the chosen Jacquet count.
