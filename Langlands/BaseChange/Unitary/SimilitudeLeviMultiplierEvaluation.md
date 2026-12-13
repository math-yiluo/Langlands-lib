# Evaluating scalar double cosets

Let $S$ be a Hausdorff commutative topological ring with compact open subring $O$. The multiplier level is the subgroup of units integral in both directions. Under `scalarGeneralLinearEquiv` its double cosets coincide with those of the integral level in $\mathrm{GL}_1(S)$ by `scalarGeneralLinearEquiv_mem_integralSubgroup_iff`. For a character trivial on the level, `multiplierSatakeTransform_levelDoubleCoset` evaluates the transform of a double coset indicator at the character value of the representative.

Over a $p$-adic field, `scalarSphericalTest` takes the corresponding rank-one spherical double coset. Its values are the scalar indicators by `sphericalDoubleCoset_value` and the level comparison. For an unramified parameter $z$, `scalarSphericalTest_satake` gives the same evaluation, namely $z^{\operatorname{ord}(g)}$ at the representative $g$. Here the principal series integral for the Satake character reduces to the character of the determinant by `rankOneSection` in `SimilitudeSplitSatakeEvaluation`. Integrality of both a unit and its inverse forces order zero on the level.

Both integral evaluations translate the representative to the identity. In the commutative unit group a double coset is one translate of the level, so the remaining integral is the character value times the level volume, which is one.
