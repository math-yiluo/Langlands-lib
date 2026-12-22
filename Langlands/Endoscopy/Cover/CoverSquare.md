# Changing the kernel and pulling back a cover

`CoverSquareStatement` is the extension argument behind T. Kaletha,
*Covers of reductive groups and functoriality*, arXiv 2209.14357v2,
Construction 2.7.1 and Fact 2.7.4(1)–(2), pp. 37–38. The source is
`kaletha-covers-2209-14357-v2`, SHA-256
`0af7344c026fe891dba6789fccf2cdbd1dfa71a114f0bba1009a42f9290764c1`.
The formulation separates this step from the construction of the initial
map between the covers.

Let $K\to A\to S$ and $B\to E\to G$ be topologically exact central
extensions with compact abelian kernels. Assume $A,B,E$ are Hausdorff
topological groups, $A$ is locally compact and $S$ is Hausdorff.
Suppose $z:A\to E$ is continuous, induces $d:S\to G$ on the quotients
and restricts to the continuous map $p:K\to B$ on the kernels. These
last two equations are `Over`. There is a unique continuous homomorphism
from the pushout $p_*A$ to $E$ extending $z$, inducing the identity on
$B$ and realizing `CartesianCover`. This means the map to $E$ together
with the projection to $S$ gives a topological group isomorphism

$$p_*A\simeq E\times_G S.$$

For the torus application $p$ is the map on pseudo-fundamental groups.
The same assertion allows a further change to a compact kernel, including
a finite group of roots of unity or the circle, by taking the corresponding
pushout on the target and composing the original map with its projection.
