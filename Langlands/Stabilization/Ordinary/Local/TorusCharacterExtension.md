# Extending functions at retained places

This is a topological comparison for the sum of local functions in
Arthur, *A stable trace formula III*, §8, Lemma 8.1, pp. 118–124.
The other terms in `TorusPointVanishingStatement` are grouped into a
function of character values. `TorusCharacterExtensionStatement` gives
a way to express a local term in those coordinates, including when the
local function is continuous only on the regular locus.

Let $T$ be an affine torus over $F$, split over $E$, and let $K,L$
be fields equipped with topologies.
Both $K$ and $E$ embed in $L$ over $F$. The topology of $K$ makes the
inclusion $K\to L$ a closed embedding. Assume $L$ is a topological
ring and $L^\times$ is metrizable. For applications $K$ and $L$ can
be completions at compatible places. Write $X=X^*(T_E)$.

The map `TorusNorm.characterValuesAt` sends $x\in T(K)$ to
$$j(x)=(\chi(x_L))_{\chi\in X}.$$
It embeds the affine point group as a closed subspace of
$(L^\times)^X$. On the image of $T(F)$ its coordinates are obtained
by applying $E\to L$ to the rational character values.

Fix any subset $B$ of this product. If a complex function $f$ on
$T(K)$ is continuous on $j^{-1}(B)$, there is a complex function
$g$ on the product, continuous on $B$, with $g(j(x))=f(x)$ for
$j(x)\in B$. For example $B$ may require a list of coordinates to
differ from $1$. There is no continuity requirement along the
excluded locus, nor any claim that $g$ is a character.

This comparison follows from affine point coordinates, split torus
coordinates and Tietze extension on the subspace $B$. The character
lattice is countable, so the product is metrizable. The use of
extension here serves to make the local summand available on a
larger space of tuples.
