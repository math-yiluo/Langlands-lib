# Integral orbital support for irreducible reduction

`kpResidualUnitSupport` gives the lattice argument needed to compare two unit tests in the prime block of Kazhdan–Patterson (1986), §5. It generalizes the normalization argument of `BaseChange.ResidualTrace.exists_det_eq_pow_mul` to conjugates whose reductions need not coincide. The rank is positive.

Suppose $g$ and $y^{-1}gy$ are integral units and the reduction of $g$ has irreducible characteristic polynomial. Divide $y$ by an entry $z$ of maximum absolute value. The resulting integral matrix $M$ has nonzero reduction and intertwines the two reductions. Its image modulo the maximal ideal is therefore the entire space, by `IrreducibleCharpoly.det_ne_zero_of_mul_eq_mul`. Hence $M$ has unit determinant and integral inverse. Conjugation by $y$ preserves every integral unit, and $\det y$ is $z^d$ times a unit in rank $d$. Every character trivial on units with kernel index $d$ kills this determinant.

`kpResidualUnitShift` uses this result in both directions for two integral units with irreducible reduction over a characteristic-zero local field. Irreducibility also lifts, giving regular semisimplicity. The shift comparison of `KPUnramifiedWeightShift` then requires only the prescribed principal-unit shift and equality of the signed normalization constants in addition to the character hypotheses.
