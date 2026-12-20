# Comparison of the two periods for one regular split power

`splitClassDifference` takes the ordinary class period at the diagonal matrix
$x$ attached to an ordered regular split pair and subtracts the covering class
period at $x^n$. Both periods use the same window in the ordinary quotient and
the same quotient measure.

Suppose that $x^n$ is regular semisimple, that the tests form a
`kpJointSplitPair`, and that each matching operator satisfies
`MatchesSplitScalar`. For a fixed translation, compatible quotient measure and
common split centralizer measures, `splitClassPeriod_difference` gives the
following formula for every sufficiently large finite set $S$ of finite places
and every `OrbitEvaluationData` on that set. For all sufficiently large real
cutoffs, the difference is

$$
-\operatorname{splitDegreeFactor}\sum_{i\in I\sqcup S}
\operatorname{splitOrbitProduct}_i,
$$

where $I$ is the set of infinite places. Each summand uses the local height
at $i$, the linear minus covering order for the weighted factor, and the
ordinary factors at the remaining blocks. All infinite places together form
one block. The formula concerns a single pair and contains no multiplicity
for the map from classes to their powers.

## Derivation

By `coveringClassPeriod_eq_ordinary` the second period can be evaluated at
$x$ with `powerOrbitExtension`. Apply `splitClassPeriod_affine` to both
ordinary periods. Use `splitDiagonalMeasures_integral` to express the two
slopes on the same orbital quotient. `SplitPowerComparison.integral_eq`
factors the integrals there and matches each unweighted block. Thus the
terms proportional to the cutoff cancel. For the constant terms,
`splitDiagonalMeasures_integral_weight` and `powerOrbitExtension_spec`
identify each difference with the integrals in
`orbitWeightDifference_eq_splitOrbitProduct`. Subtraction of the two
affine formulas gives the minus sign. Taking the union of the four finite
threshold sets makes all identities applicable together.
