# Level units after central averaging

`kpTraceLinearTailUnit` is the indicator of the integral subgroup at a number field place. Its covering counterpart `kpTraceTailUnit` includes the inverse coefficient character in cocycle coordinates. The local calculation below explains the unit determinant restriction in `kpTraceFactoredPair`.

Let $x$ have unit determinant and let $z$ be central. If $zx$ is integral invertible, then the determinant of $z$ is a unit. The matrix $z$ is scalar, so the positive rank power of that scalar is a unit. At a finite place `mem_unitGroup_of_pow_mem` and `diagonalUnits_mem_integralSubgroup_iff` show that $z$ itself lies in the integral subgroup. At an infinite place the integral ring is the full field. Thus $zx$ belongs to the subgroup exactly when both factors do.

For the cover the same argument applies to the projections. Where the level equals the integral subgroup, the local cocycle is trivial on pairs from that subgroup, so the coefficient coordinates multiply. Consequently both unit functions satisfy $f(zx)=f(z)f(x)$ on the indicated locus. Pulling the constant $f(x)$ through the integral proves `kpTraceLinearTailUnit_average` and `kpTraceTailUnit_average` whenever the corresponding central average at one equals one.

`kpTraceTailUnit_of_genuine` recovers the covering unit outside a finite set from genuineness with inverse coefficient character, value one on lifted levels, and support above the levels. `kpTraceFactoredPair.of_centerAverage` combines these results with the assumed global product identities and local normalizations at one. The support lemmas of `KPTraceTensorSupport` provide a way to establish those normalizations from a uniform formula.
