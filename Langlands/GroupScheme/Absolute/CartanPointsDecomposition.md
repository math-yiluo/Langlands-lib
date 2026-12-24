# The Cartan subgroup on rational points

`Langlands.GroupScheme.cartanPointsDecomposition` proves
`CartanPointsDecompositionStatement`. The structural ingredients correspond to
Milne, *Algebraic Groups* (2017), Corollary 17.39(c), Proposition 17.44,
Corollary 16.48 and Lemma 15.2. The application to cohomology is in Serre,
*Galois Cohomology*, III.4.3, proof of Theorem 4(ii).

Let $S$ be the given maximal torus and $k$ the algebraically closed base field
of characteristic zero. If a rational point commutes with $S(k)$, conjugation
by that point fixes the inclusion of $S$ on rational points. Since $S$ is
smooth and hence reduced, `hom_ext_rationalPoints` upgrades this equality to
one of morphisms. Thus the point belongs to the scheme-theoretic centralizer.

For connected ambient group, represent the centralizer by a Cartan subgroup
$C$. Its structure theorem gives smoothness, connectedness and nilpotence.
The map from $S$ factors through $C$ as a maximal torus there. Applying
`solvableMaximalTorusSemidirect` to this factorization gives a smooth
unipotent subgroup and a factorization of every point of $C$ as a unipotent
point times a torus point. Membership in the centralizer allows the factors
to be interchanged.

In general, factor the maximal torus through the identity component and use
the connected case there. Take $U$ to be the image in $G(k)$ of the rational
points of the resulting unipotent subgroup. The inclusion of the identity
component is a monomorphism, so commutation can be checked after inclusion.
The intersection with $S(k)$ is trivial by the split torus and unipotent
subgroup intersection theorem. Finally, the closed immersion of the unipotent
subgroup induces an equivalence of its rational points with $U$. This
transports nilpotence and conjugates each positive power map to a bijection
on $U$.
