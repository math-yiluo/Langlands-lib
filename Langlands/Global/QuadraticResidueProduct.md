# Special unitary counts over extended primes

An automorphism of the ring of integers fixing the integers of the base
field preserves every ideal extended from that field. This gives an
involution on each quotient when the original automorphism squares to one.

Let $E/F$ be quadratic and $w$ a finite place of $F$. The ideal norm formula
`Ideal.absNorm_algebraMap` gives $|\mathcal O_E/w\mathcal O_E|=(Nw)^2$.
The map on quotients induced by the inclusion of integer rings makes this
quotient an algebra over the residue field at $w$. The induced involution
`extendedPrimeInvolution` fixes the scalars. With a unit difference,
`normalizedFiniteGroupOrder_extendedPrime` therefore follows from
`normalizedFiniteGroupOrder_quadraticResidue`.

For $K\subset F$ and $v$ unramified in $F/K$, suppose an isomorphism from
$\mathcal O_E/v\mathcal O_E$ to an involutive ring intertwines the
involutions on integer classes. Compose its inverse with
`intermediateResidueEquiv` to obtain the product over $w\mid v$.
A unit difference in the ring gives a unit difference in each factor.
The sum of the inertia degrees is $[F:K]$, and $Nw=(Nv)^{f(w/v)}$.
Thus `normalizedFiniteGroupOrder_hermitianProduct` and the single-place
calculation give `normalizedFiniteGroupOrder_intermediateResidue`.
For Hermitian dimension $m>0$ the divisor in the count is
$(Nv)^{[F:K](m^2-1)}$. The sign at $w$ depends only on whether
$\mathcal O_E/w\mathcal O_E$ is a field.
