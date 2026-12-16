# The neutral group and components after a discrete quotient

This module states the group comparison used in Ngô, *Le lemme fondamental
pour les algèbres de Lie*, §§8.1.9–10, pp. 138–139 and the proof of
Proposition 8.1.13, p. 140. It gives no proof.

For commutative group schemes $G,Q$ locally of finite type over a finite
field $k$, `IsGroupQuotient` says that the homomorphism $q:G\to Q$
represents the fppf quotient for translation by a discrete torsion-free
subgroup $L$. The homomorphism `geometricHom` is its action on points over
$\bar k$.

`LatticeGroupStatement` asserts that $q$ is étale and surjective, and that
on geometric points it is onto with kernel $L(\bar k)$. The induced map
$G^0\to Q^0$ is an isomorphism over $k$, with the triangle for the two
inclusions recorded explicitly. Thus this map preserves the neutral group
used in the denominator of the count. The map on geometric component groups
is surjective with kernel the image of $L(\bar k)$. The target is
quasi-compact over $k$ if and only if $L(\bar k)$ is a component lattice,
meaning torsion-free, stable under geometric Frobenius and of finite-index
image on components.

For the geometric argument, the quotient map is locally a projection with
étale fibre $L$. The geometric neutral points of $G$ are torsion, so the
étale kernel of the restriction to the neutral group is trivial. Its open
image is a connected subgroup and equals $Q^0$. Passing to geometric points
modulo neutral points gives the component comparison. Each geometric
component is a translate of the quasi-compact neutral component, explaining
the finite-index criterion.
