# Simultaneous trace interpolation at fixed cell levels

Fix an identification of the local field with a $p$-adic field by a bicontinuous field isomorphism. For an irreducible admissible ordinary object, `kpCellLinearSpectrum` returns its unique spherical parameter if one exists, and `none` otherwise. The ordinary representation is transported to the test group by `kpCellOrdinaryModel`. For genuine irreducible admissible objects the corresponding parameter is `kpSectionSpectrum`.

`IsKPSectionTracePair` specifies a single system of strict weight coefficients for two sets of objects and a function $b$ of the optional parameter. The ordinary and power section tests must satisfy star orbital matching, with the latter anti-genuine. For every Haar measure and every object in the respective sets, the required traces are

$$
 \mu(I)b(t), \qquad |\mu_n(F)|\,\nu(\widetilde I)b(\widetilde t).
$$

Here $I$ is the Levi congruence level for the partition into singletons, and $\widetilde I$ is its lift. The parameters $t$ and $\widetilde t$ refer to the respective objects. The covered parameter uses the indicated measure $\nu$.

Suppose the integral splitting is normalized, the diagonal cocycle has the indicated Hilbert pairing with determinant twist, the degree is a unit and coprime to the residue characteristic, the field contains a primitive root of the required order, and the standard generators exist for the chosen uniformizer. For $b(\mathrm{none})=0$, `exists_kpSectionTracePair_finite` gives such a pair on finite sets. Take the union of the supports of the two families of exponent multisets and interpolate using `exists_kpSectionInterpolation`. On the ordinary side `kpCellProjection_linear` and uniqueness of the parameter identify the normalized ordered projections. On the genuine side divide the count in `kpSectionCellCount_eq` by the nonzero Weyl stabilizer size. This gives the hypotheses of both trace formulas in `KPSectionInterpolation`.

`exists_kpSectionTracePair` requires finiteness only for the subsets with nonzero fixed spaces at the respective cell levels. Following `KPCellProjectionLevel`, first interpolate on these subsets. The power section scalar preserves bi-invariance of each projected cell, so both interpolated tests act with zero trace on the remaining objects. Applying the finite theorem separately to a singleton shows that the prescribed trace there is also zero.
