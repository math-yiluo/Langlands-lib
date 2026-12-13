# Large Steinberg rows and homogeneous tests

`CyclicSpherical.rowData` obtains admissibility from `cyclicSteinbergOrderSliceAtRank`. For a shape consisting of one block, the integral order has no strict inequalities. The unit determinant slice of this order is the standard maximal compact subgroup by the invertibility criterion `mem_J0_iff_inOrd`. The index normalization is one. The order-slice formula gives zero on this indicator if the ambient rank differs from the cycle length. The normalized operator is the identity on the column-parahoric invariants, hence it can be omitted on this test. The ordinary trace of the indicator is the dimension of the spherical fixed space, so this dimension is zero. The trace on every element of the spherical algebra then vanishes.

`shift_trace` treats the determinant power in the balanced Jacquet factors. Moving the twist to the test function multiplies it by a scalar on each determinant-order slice. At order $a$ the scalar is $(q^{-a})^s$, with $s$ the twisting exponent.

`shiftedRow` combines these calculations with `rowTrace_eval`. The kernel criterion on the twisting character makes its uniformizer value primitive of order $r$. If the rank equals $r$, the row size is one and the scalar above multiplies `rowEval`. In every other case the result vanishes.

This argument is an internal step in the spherical trace computation of J.-L. Waldspurger, [*Sur les intégrales orbitales tordues pour les groupes linéaires, un lemme fondamental*](https://doi.org/10.4153/CJM-1991-049-5), VIII.2–3, printed pp. 892–894. The comparison is used in `CyclicInductionSphericalSlopeTrace`.
