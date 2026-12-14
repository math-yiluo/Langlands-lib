# A common elliptic character witness for a summable trace comparison

`kpTraceEllipticWitness` proves `KPTraceEllipticWitnessStatement`. Take the local data of `KPEllipticStarTestStatement` with unitary scalar character and prescribed Haar measures on the two groups and their centers. Suppose that on every centrally matching pair the linear trace is a summable weighted sum of traces of genuine irreducible admissible unitarizable representations of the cover.

Some index with nonzero weight has the prescribed action on scalar powers. There is a regular elliptic element with regular elliptic power where the linear character is nonzero and the selected covering character is nonzero at the corrected star. This conclusion concerns a single pair of character values and does not assert square-integrability of the covering representation.

## Derivation

First `kpTraceScalarRestriction` keeps the comparison with just those terms having the required action on scalar powers. Choose a point with nonzero root sum using `kpEllipticStarNonvanishing`. The linear character there is nonzero because all the roots are scalar translates by roots of unity and the scalar character kills them.

Restrict to a neighborhood where the linear distribution has this constant value and the powers remain regular elliptic. By `kpRegularStarSupport`, a compact open indicator supported in the corrected star image of this neighborhood has nonzero trace on its pullback. Use `kpRegularStarPullbackTest` for matching and rescale the covering function by `kpTrace_centerAverage_rescale` to accommodate the prescribed covering center measure.

If no index and element have the stated properties, every remaining index of nonzero weight has zero character throughout the support of the indicator. Indeed, `coverRegularValues` supplies covering character values there. Each point comes from a root in the chosen neighborhood. The root is regular elliptic by `kpTrace_elliptic_of_power` and the linear character takes the chosen nonzero value by uniqueness of local distribution values. It follows by `eq_of_hasLocalValue_of_support` that each such trace vanishes. The comparison would then give zero linear trace, a contradiction. This reasoning requires no pointwise summation of characters.
