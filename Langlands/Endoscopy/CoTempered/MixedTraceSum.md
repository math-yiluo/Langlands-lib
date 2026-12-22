# From a parameter trace identity to a direct sum of pairs

`TraceSum.of_trace` interprets the character identity in the definition of a mixed GL row. If an L-parameter over the standalone Weil group of $E$ has trace equal to the sum of the traces of a family at every Weil element and every Deligne element, its geometric Weil–Deligne pair is equivalent to the direct sum of the individual pairs. The carrier universe of the pairs is arbitrary.

First form the literal block diagonal using `directSumL`. In `diagonalEquiv`, gathering coordinates by the summand index intertwines the Weil actions by the block matrix multiplication formula. The upper root action has the same block structure. Its entrywise derivative at zero is the block diagonal of the derivatives, since every off-block entry is identically zero. Thus the same linear map intertwines monodromy.

`changeWeil` transfers the two parameters to the Weil subgroup in the common closure. There, complete reducibility and the equality of characters give equality of L-classes by `StandardParameter.class_eq_of_character_eq`. The conjugating matrix intertwines the original parameters by surjectivity of the change of Weil coordinates. Composing its pair equivalence with the inverse of `diagonalEquiv` yields the assertion.

This is a consequence of the parameter and complete reducibility results used to compute the ordinary labels in the mixed comparison of AGIKMS, Corollary 4.5.3 and §7.6.
