# Inflation, restriction and localization

This module proves the initial exactness in (3.18) and the left
localization square in T. Kaletha, *Global rigid inner forms* (2018),
§3.6. Let $E$ be any global extension with projection $q$ and inclusion
$i$ of the band. For a group $G$ with Galois action and central subgroup
$Z$, the sequence is
$$
1\longrightarrow H^1(\Gamma,G)\longrightarrow H^1(P\to E,Z\to G)
\longrightarrow \operatorname{Hom}_F(P,Z).
$$
The last term uses the locally constant equivariant homomorphisms on
geometric points in `InvariantHom`. Exactness here means injectivity of
inflation and identification of its image with the fiber of restriction
over the trivial homomorphism.

A coboundary comparison between inflated cocycles can be evaluated at
any lift of each Galois element, proving injectivity. Inflation is
trivial on the band. Conversely, suppose that a cocycle $z$ is trivial
on the band and choose a continuous normalized section $s$. Writing
$x=i(p)s(q(x))$ gives $z(x)=z(s(q(x)))$ by the cocycle law. Evaluating
this equality at $s(\sigma)s(\tau)$ proves that $z\circ s$ is a Galois
cocycle. It is locally constant by continuity of $s$. Its inflation is
$z$, which proves `mem_range_inflation_iff` and yields `inflationEquiv`.
In particular `trivialSubgroupEquiv` identifies ordinary Galois
cohomology with all rigid classes when $Z=1$.

`CoefficientMap.galoisLocalization` restricts along the decomposition
homomorphism and applies the map on coefficient points. The same
coefficient map carries any comparison between representatives to a
local comparison. Since a localizing map lies over the decomposition
homomorphism, inflation followed by rigid localization agrees on classes
with ordinary localization followed by local inflation. This is
`localization_inflation`. The other square, for restriction to the
bands, is `restriction_localization` in `Localization`.
