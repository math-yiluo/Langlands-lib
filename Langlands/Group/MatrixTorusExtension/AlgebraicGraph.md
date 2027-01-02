# Algebraicity from a maximal torus

Let $G$ and $L$ be connected reductive groups over an algebraically closed
field $k$ of characteristic zero. Suppose the restriction of a homomorphism
$m:G(k)\to L(k)$ to a split maximal torus $i:T\to G$ is induced by a
homomorphism $b:T\to L$. Then `algebraic_of_torus` constructs a group-scheme
homomorphism inducing $m$. This is a graph argument using the rational point
results in `RationalGeneration`.

Take the subgroup of $(G\times L)(k)$ defined by equality of the second
projection and $m$ applied to the first. By `connected_part` there is a smooth
connected affine closed subgroup $H$ with points in this graph containing
the rational images of all smooth connected affine groups mapping into the
graph on points. Write $p$ and $r$ for its two projections.

The first projection is injective on points since the second coordinate is
determined by the first. For each $x\in G(k)$ consider the homomorphism
from $T$ to the product given by

$$t\longmapsto (x i(t)x^{-1},\ m(x)b(t)m(x)^{-1}).$$

Its points lie in the graph by the homomorphism law, so they lift to $H(k)$.
Consequently the image of $p$ on points contains every conjugate of $i(T(k))$.
The conjugation morphism from $G\times T$ to $G$ is dominant by
`TorusConjugation.denseRange_conjugation`. Applying `two_factors` shows that
these conjugates generate $G(k)$, proving surjectivity.

The lemma `isIso_of_bijective_points` justifies inverting $p$. Its full
kernel is affine of finite type and reduced by Cartier's theorem. All its
rational points are the identity, so rational point density makes its closed
identity section an isomorphism. Thus $p$ is a monomorphism, hence a closed
immersion by `HomImage.isClosedSubgroup_of_mono`. The same density argument
applied to this immersion into $G$ makes it an isomorphism. The composite
$r\circ p^{-1}$ induces $m$ by the graph equation.
