# A common level for unipotent orbital tests

The finite unipotent index in `KPLeviUnipotentIndex` and the interpolation theorem
in `KPSmoothOrbitalInterpolation` give the following uniform version of orbit
separation. This is an internal deduction for use in comparing coefficients.

For a single block, rank greater than one and `KPMezoAssumptionOne`, take one
representative of each nonidentity rational unipotent class. Lift its $n$th
power by the rational splitting. Fix a nonzero measure on each corresponding
centralizer quotient whose pushforward to the orbit is finite on compact sets.
Then `exists_unipotent_dual_tests` produces smooth compactly supported
anti-genuine tests with orbital integral matrix equal to the identity. All tests
have support in one compact set and are left and right invariant under a common
finite-level subgroup.

Indeed, taking powers preserves these unipotent classes, so interpolation
applies to the single-coordinate vectors. For a finite family of cover tests,
`exists_common_test_bounds` starts with empty support and the kernel of the
archimedean projection. At each insertion it takes the union with the new
topological support and intersects the level with both new invariance groups.
`IsBoundedCoverTest` records the test condition and these bounds.

`exists_unipotent_comparison_bounds` chooses the compact set and level before
the set of places, descended coefficients and nonzero complex normalizations
$z_i$. Assume that for every anti-genuine test satisfying the bounds,
$$
\sum_i (b_i-a_i) z_i O_i(f)=0,
$$
where $O_i$ is the orbital integral just fixed. Substituting the test for $j$
gives $(b_j-a_j)z_j=0$, hence $a_j=b_j$. The scalar reduction
`CoefficientDescent.nontrivialComparison_of_unipotent` then gives the comparison
on all supported nontrivial unipotent parts, assuming comparison in the cases
with nonscalar semisimple part. The vanishing identity and these other cases
remain hypotheses. Changing the orbital measures arbitrarily after fixing the
bounds is outside this result.
