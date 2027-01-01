# Adaptation by restriction of ambient matching data

`adaptedNorm` proves `AdaptedNormStatement` by restricting the relative
transfer data of `Rational.MatchingData` to the source entries of a row.
The two bifactors required by `Row.Adapted` use the same joint pairings.
They differ only in which orbits occur in their root products.

## Restriction on roots

`RootLine.zero_restriction` embeds the weight-zero subproduct using the
given equivalence of orbits. The retained terms agree by the identity
field isomorphism. Any missing orbit has nonzero weight. Were it symmetric,
a Galois element would give equality of the weight and its negative.
Thus minimality of the χ-data makes the character on the whole term
field trivial, since `AtRoot` sends each unit into the corresponding
root field and identifies the character values there. The identity
involution on the omitted orbits therefore satisfies `RootRestriction`.
Their contributions are all one, so `Fintype.prod_of_injective` identifies
the two values of `RootProduct.deltaII`.

The module also gives the canonical displays for the actual products of
`TwistedTransferFactor.RestrictedRoots`. `RootLine.displays_initial` uses
scalar one. `RootLine.scaled` replaces each norm $z_\alpha$ by
$z_\alpha b^{m_\alpha}$ for a rational scalar $b$ and the weight
$m_\alpha$ of the root. Galois invariance and oddness of the weights
preserve equivariance and inversion. At a scalar where all arguments are
nonzero, `RootLine.displays_scaled` uses the inclusions of the root fields and the
original χ-data to display the new product.

## The row

For a source entry $x$, let $p_x$ be its point pulled back by the chart
and let $\delta$ be the fixed target representative. If $p_x$ were outside
the matching locus, `NormData.extend` would give zero in the coefficient
formula. The row coefficient $a_x$ is a unit, so $q_x=(\delta,p_x)$ is a
rational match. Pull back the ambient roots along $x\mapsto q_x$ and the
pairings along $(x,y)\mapsto(q_x,q_y)$.

Writing $c$ for `twistRoot`, the coefficient formula now gives
$a_x=c\Delta(q_x)$ in $\mathbb C$. Cross multiplication gives
$a_x a_y^{-1}=\Delta(q_x)\Delta(q_y)^{-1}$ in $\mathbb C^\times$.
`Factors.ratio` identifies the right side with the relative factor of
the pulled back data. This argument requires no base entry, so it also
applies to the empty list.

For the second bifactor choose a display separately at each $q_x$ and
take its weight-zero subproduct, retaining the joint pairing of the
restricted list. The comparison on both torus
complexes uses identity maps and unit cochains whose boundaries are one.
This supplies the restriction clauses of `Row.Adapted`. The point and
orbit hypotheses supply its remaining clauses directly.
