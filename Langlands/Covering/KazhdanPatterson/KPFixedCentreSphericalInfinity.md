# Spherical vectors on the ordinary infinite factor

`HasKPInfiniteSphericalVector` means that an action of the infinite adelic group
admits a nonzero vector fixed by its standard compact subgroup.
`kpLinearInfiniteRepresentation_spherical` takes a cuspidal summand `S` whose
realization is spherical at infinity. It produces a nonzero vector of the
Hilbert space of `kpLinearFactors S` fixed by `standardInfiniteCompact` in
`kpLinearInfiniteRepresentation S`. This is the infinite representation used
in computing the ordinary restricted trace.

The argument uses an elementary observation about unitary representations,
`exists_fixedVector_of_commuting_occurrence`. Suppose that the images of two
homomorphisms from groups $A,B$ commute and their product is the whole group
$G$. Let $J$ be a nonzero bounded intertwiner from a unitary action of $A$
into the restriction of an irreducible unitary action $\pi$ of $G$. Its
adjoint $P$ intertwines in the reverse direction by unitarity. The intersection
of the kernels of $P\pi(g)$ is closed and invariant. It is proper since $P$
is nonzero, so it vanishes. For any nonzero $x$ fixed by a subgroup of $A$,
there is then some $g=ab$ for which $P\pi(ab)x$ is nonzero. Equivariance
implies $P\pi(b)x$ is nonzero, and commutation with $b$ implies that this
vector is fixed by the given subgroup.

For the application, `exists_kpLinearSphericalVector` supplies $x$ in the
cuspidal closure, and `chartedInfiniteOccurrence` supplies $J$ after
restricting its codomain to that closure. The adelic general linear group
splits as the product of its infinite and finite parts. Transport these
inclusions to the group of adelic points and use irreducibility of the action
on the closure to apply the observation.
