# Localization for a pinned dual group and its standard Levis

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, `moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`,
VI.6.1, lemma on printed p. 705, and the comparison of the localization
factors in VI.6.2, pp. 706–707.

Let $D$ be a reduced based root datum on the original side. A pinning
gives a homomorphism $s$ of the absolute Galois group of the number field
$F$ into the based automorphisms of $D$. Assume its kernel is open.
`pinnedTorusAction` acts on the cocharacter lattice $Y$ of $D$, the
character lattice of the dual maximal torus. Since the coweight map of
a root datum automorphism is contravariant, the left action uses the
coweight map of $s(g^{-1})$. This agrees on complex points with
[dualAction](../../Endoscopy/DualTorus.md).

For a stable subset $S$ of the base, consider the dual standard Levi
with simple roots $\alpha_i^\vee$ for $i\in S$. For the whole dual group
take $S$ equal to the full base. Let $A$ be a
[CentreModel](../Coefficient/Global.md) with character module $M$.
`PinnedCentreLocalizationStatement` assumes an equivariant surjection
$p:Y\to M$ with
$$
\ker p=\sum_{i\in S}\mathbb Z\alpha_i^\vee .
$$
This is the character description of restriction from the maximal torus
to the Levi centre. The statement explicitly requires this presentation
of the centre. It does not construct a matrix realization of the Levi.

The action on $Y$ has open kernel, and precomposition by $p$ induces an
isomorphism of the degree-one localization kernels of the complex points
attached to $M$ and $Y$. In particular `A.kernelOrder` equals the order of
the latter kernel. For two such presentations with the same $D,s$, the
right hand side is independent of $S$. This gives the comparison between
a group and its Levi for each of the two dual groups in VI.6.1, once the
character presentations are specified. For the endoscopic group its own
based datum is used, with dual maximal torus $\widehat T^{\widehat\theta,0}$.
The remaining automorphism, component and determinant factors of VI.6.2
are separate from this assertion.
