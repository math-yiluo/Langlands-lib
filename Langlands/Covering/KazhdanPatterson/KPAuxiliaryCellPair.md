# Auxiliary cell pairs with a prescribed cuspidal parameter

Let $V$ be the selected finite places, $U$ a subset of $V$, and $i$ a member of the spherical cuspidal family for an exceptional set $W$. Suppose every place of $U$ lies outside $W$, is tame and has the specified tame splitting. Assume positive $r$ for rank $r+1$ and the first Mezo assumption.

`exists_auxiliaryCellPairs` inserts simultaneous cell projections at all places in $U$ for prescribed sets of ordinary and genuine competitors finite at those places. Both families of tests agree with the supplied tests on the complement. At each auxiliary place `AuxiliaryCellPair` gives a tuple with the parameter of $i$ and an actual local component of its realization. It records bi-invariance at the singleton Levi congruence subgroup and its lift, and `IsKPFiniteCellProjection` supplies anti-genuineness, orbital matching and both local trace assertions.

For each auxiliary place, identify the splitting with the tame splitting and apply `hasCuspidalCellProjection`. Choose interpolation coefficients for the two given finite sets. The two interpolated tests are bi-invariant at the required levels by `kpInterpolatedCellTest_mem` and `kpInterpolatedCoverTest_mem`. At every other place take the original pair with a dummy tuple. Dependent choice assembles the simultaneous families.
