# Weyl integrals on a complementary subgroup

For the unnormalized operator in [AGIKMS v3](https://arxiv.org/abs/2410.13504v3),
§1.7, pp. 23–24, `Lift.RadicalIntegral` gives the integral on a subgroup
\(U\) of the target radical. The integrand at \(g\) is
\(u\mapsto f(\tilde w^{-1}ug)\). The action for testing the weak
integral is the original inducing representation. The value is the
evaluation at \(g\) of the proposed intertwining operator on \(f\).

Suppose \(U\) is a closed complement of the quotient kernel and every
compact set in the source radical is contained in a compact subgroup.
`Lift.realizes_iff_radicalIntegral` proves equivalence to `Lift.Realizes`
for the pushforward measure `Lift.quotientMeasure`. The source half
modulus is one on the radical by compact containment. Since the Levi
projection is trivial there, `Parabolic.radical_eval` gives left
invariance of each normalized section. Thus the integrand descends
to the quotient. Change of variables by the complement homeomorphism
identifies the scalar absolute convergence conditions and the values
against all smooth dual tests.

`Lift.quotientMeasure_invariant` applies the comparison of Haar measures
in `ComplementMeasure` with compact containment in the target radical
and Haar measure on \(U\). The identification of integrals itself works
for any Borel measure on \(U\). No analytic continuation is used.
