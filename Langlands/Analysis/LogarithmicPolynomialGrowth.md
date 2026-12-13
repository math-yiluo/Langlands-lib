# Growth of normally convergent logarithmic polynomial expansions

The estimates here isolate two steps in the closed chamber growth
argument for Casselman and Miličić, *Asymptotic behavior of matrix
coefficients of admissible representations*, §7. The hypotheses on
series are expressed in the signed logarithmic coordinates used for
joint reconstruction.

## Uniform growth in a face

Fix a compact parameter set. Suppose the joint polynomials have degree
at most $d$ and the real parts of all occurring exponents are bounded
by a real linear form on the cone of nonpositive active directions.
The central coordinates in this cone are arbitrary. For every fixed
point below the active thresholds, assume the series terms have a
summable majorant uniform in the parameters.

`logarithmicSamplingRegion` restricts the active coordinates to the open
unit intervals immediately below the thresholds. Interpolation gives
finitely many points there controlling every polynomial of degree at
most $d$ by its sampled values times a constant times $(1+\|x\|)^d$.
For $x$ at least one unit below each threshold, subtracting any sample
point gives a vector in the cone. The exponent hypothesis therefore
bounds the exponential ratio by the exponential of the linear form
on the difference. Sum the sampled majorants weighted by the reciprocal
exponentials of the linear form at the samples. The resulting summable
bound yields uniform growth of the sum with degree $d$ and the given
exponential weight.

## From faces to the closed orthant

Exponentiate every root coordinate and take the closed unit cube. At a
point of the cube use its zero coordinates as the active set. Nearby,
these coordinates are below any specified positive cutoffs. The other
coordinates have continuous logarithms there. Thus bounds holding deep
in each active set and locally in the remaining logarithmic coordinates
provide bounds in a neighborhood of each cube point. A finite subcover
gives a common constant. The argument allows a nonnegative weight and
arbitrary extra variables beyond the root coordinates.
