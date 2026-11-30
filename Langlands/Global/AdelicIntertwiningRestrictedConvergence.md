# Restricted tested intertwining terms from the inverted-root expansion

`IntertwiningRestrictedCuspidalTestFromExpansionStatement` asserts that
`IntertwiningInvertedRootExpansionStatement` implies
`IntertwiningRestrictedCuspidalTestContinuationStatement`. The first
proposition supplies a finite expansion of the intertwining operator
from \(P_{I'}\) to \(P_J\) with meromorphic coefficients whose pole
directions come from inverted roots. The second gives the corresponding
cuspidal-test identity at \(\mu=\lambda|_{P_{I'}}\) for sufficiently
regular parameters \(\lambda\) of \(P_I\). Its coefficients in the
\(P_I\) parameters have poles along the unipotent-root hyperplanes of
\(P_I\).

## Midpoint of two regular parameters

`StandardParabolicFamily.exists_restricted_regular_midpoints` uses the
positivity condition on the Weyl element in the standard-parabolic
constant-term formula. Fix source and reflected regularity thresholds.
Choose \(v\) such that its negative Weyl transport is regular for
\(P_J\) at both thresholds. For \(\mu=\lambda|_{P_{I'}}\), the
source endpoint is \(2\mu-v\).

A positive source root that vanishes on the split component of \(P_I\)
lies in the real span of its simple roots. The Weyl image is positive
by `one_tmul_notMem_span_of_inverted` and remains nonzero on the
split component of the target Levi by covariance of the root form.
The root form at \(2\mu-v\) then has the same real value as the
transported root form at the negative Weyl transport of \(v\).
For every other source root, its form at \(\mu\) equals the
form of a unipotent root of \(P_I\) at \(\lambda\).
Finiteness of the source roots permits a single regularity threshold on
\(\lambda\) that controls the shift by \(v\) for all these inequalities.

## Cuspidal-test identity

`intertwiningRestrictedCuspidalTestFromExpansion` takes the convex hull
of the source-regular and reflected-regular regions. Each is open in
every complex linear coordinate system, using the Weyl linear
equivalence for the reflected region. Their convex hull is open in
the same charts. The integral converges absolutely on both regions
by `intertwiningIntegrability` and
`intertwiningReflectedRegionIntegrability`. For each adelic evaluation
point, the norm of the integrand is convex in the parameter.
`convex_setOf_integrable` then gives convergence on the entire hull.

`exists_invertedRootCuspidalTestExpansion_on` gives the tested identity
on that hull, including every sufficiently regular restricted parameter
by the midpoint lemma. `StandardParabolicFamily.exists_restrict_invertedRootCoefficients`
pulls the coefficients back to \(P_I\) with the required root poles.
Their agreement with the original coefficients on the hull gives the
tested identity there in the restricted parameters.

## Source

The reduction combines the parameter restriction and Weyl positivity
of the geometric lemma in Bernstein–Lapid, *On the meromorphic
continuation of Eisenstein series*, J. Amer. Math. Soc. 37 (2024),
§6.10, pp. 207–208, especially (6.18), with the intertwining expansion
and its root directions from Theorem 2.3 (3), (6) and §8.6. The convex
hull argument derives the required agreement using the two convergence
regions.
