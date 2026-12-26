# Finiteness from a common matrix coefficient

For the outside sums in Arthur, *A stable trace formula I*, §3,
pp. 44–45, (3.12), one fixes a local inducing representation and
varies the outside data. Here is a sufficient criterion for finiteness
of a family in the discrete support at one radius. It is derived
from detection by ordinary tests and finiteness at fixed compact
profiles.

Let $H$ be the norm-one subgroup and $U$ an open subgroup of the
adelic group containing the image of the archimedean test compact
$K$. `CommonCoefficient U s` supplies a continuous function $c$ on
$H$ with $c(1)=1$. For each irreducible class $\pi\in s$ there must
be a vector $p_\pi$ in its model with
$$
\langle p_\pi,\pi(g)p_\pi\rangle=c(g)\qquad(g\in H\cap U).
$$
The inner product is linear in the second argument. Only this
restriction of $c$ enters the pairing. The smoothness assumption
on the group scheme permits the use of adelic test bumps.

## One test for the family

`test` constructs a single norm-one Hecke test $f$ vanishing off $U$
with $\int_H f(g)c(g)\,dg\ne0$, using the given Haar measure. The
initial nonnegative bump on the adelic group is positive at the
identity, is supported in $U$ and restricts to a function supported
where the real part of $c$ is positive. The real part of its pairing
is strictly positive.

For a continuous family of translations, the translated pairings
are continuous by the compact support estimate of `NormOneDetectionProof`.
When the identity translation gives a nonzero pairing, density of
finite weights on $K$ gives a weight for which the averaged pairing
remains nonzero. The interchange of integrations uses
`integral_average_normOne`. The inverse translations preserve $U$,
so the new test still vanishes off $U$. Apply this argument on the
right and then on the left. The resulting function has finite
compact translates on both sides and belongs to the ordinary test
space. `detected` evaluates each integrated operator against its
chosen vector. Every resulting scalar equals the same nonzero pairing.

## Passage to the discrete support

`finite` assumes that $s$ lies in the support of a discrete
component at radius $t$ and that the component satisfies
`FiniteProfiles t`. With its Haar measure, take the translated
square at the identity. `normOneSquare` puts it in the test space.
On each class it acts by $A^*A$ for the nonzero integrated operator
$A$ of the common test. The profile hypothesis gives traceability,
and the trace of $A^*A$ is nonzero by the Hilbert basis formula.
`TraceFamily.finite_visible` now applies to this one square.
The criterion leaves the common coefficient and the profile bound
to be verified for the particular inducing family.
