# Proof of the common-Levi wave-packet constant-term formula

`commonLeviConstantTerm` proves `CommonLeviConstantTermStatement` for the
density-weighted one-orbit packet on the rational points of a reductive group.
The source and target parabolics have the same literal Levi. Under the
statement's compactness, measure normalization, and Schwartz membership
hypotheses, the normalized induced constant term is the orbit integral of
the normalized Weyl comparison sum multiplied by
`γ(G|M) c(G|M)²`. The theorem includes integrability of the radical integrand
and of each Weyl summand.

The proof uses `commonLeviWeakIntegral` at the pair of identities to express
the constant term as the integral of the weak term over the radical.
`commonLeviWeakIntegralIdentity` evaluates that integral as the scaled
Weyl orbit integral. The reduction
`commonLeviConstantTermStatement_of_weakIntegral` uses these identities for
the translated section to get the equality at an arbitrary pair of ambient
arguments. Radical integrability follows from the Schwartz bound, and orbit
integrability follows from continuity of the descended Weyl coefficient on
the compact source orbit.

[Waldspurger (2003), Proposition VI.4.1(ii), printed p. 306, proof pp. 306–313](https://doi.org/10.1017/S1474748003000082)
