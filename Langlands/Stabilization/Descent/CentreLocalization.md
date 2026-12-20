# Localization for the inclusion of the dual centre in a maximal torus

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, `moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`,
VI.6.1, lemma and proof, printed p. 705.

The lemma compares $\ker^1(F,Z(\widehat G))$ with $\ker^1(F,\widehat T)$
and makes the same comparison for $\widehat G'$ with maximal torus
$\widehat T^{\widehat\theta,0}$. For either pair take $X$ to be the
character lattice of the maximal torus, $M$ the character group of the
centre and $p:X\to M$ restriction. The kernel of this surjection is the
root lattice. The Galois action preserves the pinning, hence permutes the
basis of simple roots. This gives the permutation property used by MW
for the quotient torus.

`CentreLocalizationStatement` isolates the character group argument for
any number field $F$ and abelian groups $X,M$ with open-kernel actions
$\rho,\sigma$ of $\Gamma_F$. It requires an equivariant surjection $p$
and a finite basis of $\ker p$ permuted by $\Gamma_F$. In particular it
allows torsion in $M$. No realization by a reductive group is assumed.

Write $D(X)=\operatorname{Hom}(X,\mathbb C^\times)$ with contragredient
action, using `Coefficient.centreRep` and additive notation for the units.
Then `dualCharacterMap` is precomposition by $p$, from $D(M)$ to $D(X)$.
The proposition says that the induced homomorphism in degree one restricts
to an additive isomorphism
$$
\ker^1(F,D(M)) \longrightarrow \ker^1(F,D(X)).
$$
Here [Coefficient.kerOne](../Coefficient/Centre.md) uses continuous Galois
cohomology of discrete modules and localization at every place through
`PlaceEmbeddings.standard`. The equation on underlying classes specifies
the natural map, including its direction. This formulation uses just the
module hypotheses of the comparison. It leaves the identification of the
two sets of root data with these modules to the respective applications.
