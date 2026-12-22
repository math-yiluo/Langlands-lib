# The Jordan periods as truncated idèle integrals

For the height and translated base of `KPRankTwoSplitCutoffFibre`, write $h_b(g)$ for the height of the translated base at $g$. In the coordinates $a(t)k$ of `KPRankTwoJordanIdeleOrbit`, the lower to upper diagonal ratio of $a(t)$ is $t$. The diagonal increment formula gives
$$
h_b(a(t)k)=h_b(k)-\tfrac12\log |t|.
$$
Thus `jordanIdeleCutoff` with the continuous shift `jordanHeightShift` retains exactly the points satisfying $2h_b(k)-2r\leq\log|t|$. The function `jordanSectionTest` evaluates a conjugator test at $a(t)k$.

`exists_jordanIdeleCutoff_formula` applies the orbital integral formula to any centralizer invariant conjugator test whose truncated quotient test is integrable. The measure on the product is $|t|\,d^\times t\,dk$. The common complex prefactor incorporates the rational centralizer volume and the normalization of the orbital measure.

`exists_jordanPeriods_idele` applies this to the two finite sums from `KPRankTwoJordanOrbitalTest`. For each ordinary compactly supported continuous test and each anti-genuine covering test, the respective period equals the common prefactor times the sum of truncated integrals for all sufficiently large $r$. The covering sum runs over good lifts. Integrability holds for every summand in these formulas. The prefactor is independent of both tests. The thresholds may depend on the tests.
