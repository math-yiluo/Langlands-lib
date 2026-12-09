# Reduction of the common-Levi constant term to the pair of identities

Waldspurger's proposition VI.4.1(ii) computes the normalized induced constant
term of a one-orbit wave packet along a parabolic whose Levi is the source Levi.
The Lean statement `CommonLeviConstantTermStatement` asks, at every pair of
ambient arguments, for three things: integrability of the radical integrand,
integrability of each evaluated Weyl term on the compact source orbit, and the
identity between the constant term and the source-scaled orbit integral of the
Weyl conjugacy sum.

`CommonLeviConstantTermAtOne` is that identity at the pair of identities
`g = (1, 1)`, for every smooth coherent section and every Levi point, under the
same hypotheses as `CommonLeviConstantTermStatement` and for every compatible
system of compact Weyl lifts. It drops both integrability clauses.

`commonLeviConstantTermStatement_of_atOne` proves `CommonLeviConstantTermStatement`
from `CommonLeviConstantTermAtOne`. The two integrability clauses come from
`integrable_semistandard_radical`, applied to the Schwartz packet, and from
`integrable_constantTermWeylOrbit`. The identity at an arbitrary pair of
arguments comes from `commonLeviConstantTerm_of_atOne`, which translates the
section.

`commonLeviConstantTermAtOne_of_weakIntegral` proves `CommonLeviConstantTermAtOne`
from the two halves of the weak-term computation in the module
`RationalSemistandardWavePacketWeakIntegral`. It picks a unit `τ` with `τⁿ → 0`
(`exists_unit_tendsto_pow_zero`). `CommonLeviWeakIntegralStatement` then gives the
integrability of the weak integrand and the equality of the constant term with its
integral over the radical. `CommonLeviWeakIntegralIdentityStatement` identifies
that integral with the scaled Weyl sum.
`commonLeviConstantTermStatement_of_weakIntegral` combines this with
`commonLeviConstantTermStatement_of_atOne`. This file does not prove either half of
the weak-term computation.

[Waldspurger (2003), VI.4.1(ii), printed p. 306, proof pp. 306–313](https://doi.org/10.1017/S1474748003000082)
