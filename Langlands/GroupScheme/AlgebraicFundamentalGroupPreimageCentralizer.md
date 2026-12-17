# The centralizer of the preimage torus in the simply connected cover

`PreimageTorusCentralizerStatement` concerns a connected reductive group $G$
over a field $k$ and a `Choice k G` `a`: a maximal torus $T$ of $G$
(`a.inclusion`), the derived subgroup $D$ (`a.derivedInclusion`), a simply
connected derived cover $p:G_{\mathrm{sc}}\to D$ (`a.covering`), and the
inverse image $U$ of $T$ in $G_{\mathrm{sc}}$ (`a.scTorus`, with inclusion
`a.scInclusion`; see [`AlgebraicFundamentalGroup`](AlgebraicFundamentalGroup.md)).

The statement asserts that the centralizer in $G$ of the image of $U$ is $T$:
the subgroup functor `torusCentralizer` of the composite
$U\to G_{\mathrm{sc}}\to D\to G$ (the points commuting with the whole image of
$U$ after every base change, see
[`TorusCentralizer`](Rational/TorusCentralizer.md)) equals
`SubgroupFunctor.range a.inclusion`, the subgroup functor of points of $T$.

## Mathematical content

The image $S$ of $U$ in $G$ lies in $T\cap D$. Since $p$ is a central isogeny
and $U$ is the full inverse image of $T$, $S$ is the maximal torus
$(T\cap D)^\circ$ of $D$. As $G$ is the product of its central radical
$Z(G)^\circ$ and $D$, the maximal torus $T$ is $Z(G)^\circ\cdot S$, so an
element commutes with $S$ exactly when it commutes with $T$. Finally the
centralizer of a maximal torus of a connected reductive group is the torus
itself (Milne, *Algebraic Groups* (2017), Corollary 17.84, printed p.379,
source `milne-2017-algebraic-groups`), stated in the Library as
`MaximalTorusCentralizerStatement`.

The statement is formulated with the all-test-scheme centralizer, so it is an
equality of subgroup functors on all $k$-schemes, not only of groups of
points over a field.

This file states the assertion and does not prove it.
