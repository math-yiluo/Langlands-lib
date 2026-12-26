# Descent and genuine characters

`abelianDescent` proves `AbelianDescentStatement`, the formulation of
Kaletha, *Covers of reductive groups and functoriality*, arXiv
2209.14357v2, Fact 2.4.1, Proposition 2.4.2 and Corollary 2.4.3,
pp. 26–27, for the topological groups of the construction.

## The two kernels

In `presentationCokernel`, lift two elements to the pullback used to
construct the cover. Their commutator has trivial torus coordinate.
Its other coordinate therefore belongs to the kernel of the map to the
torus, and gives the desired preimage under the simply connected lift.
Surjectivity preserves this property under reparametrization of the
lift. In a pushout the added central factors cancel from the commutator.

Write $K\to X\to G$ for the central extension, $U\to G\to C$ for
the quotient row and $i:H\to X$ for the lift of $p:H\to U$.
Exactness and injectivity of $U\to G$ give
$i(h)\in K\iff p(h)=1$. If $i$ kills $\ker p$, the open quotient
$p$ gives a continuous homomorphism $j:U\to X$ with the same image
as $i$. Containment of the commutators makes this image normal with
abelian quotient. The theorem `splitQuotient` gives the topological
extension over $C$ and recovers $X$ by pullback. This applies in
particular if $p$ is injective.

Conversely, given any descent, the composite from $H$ to its total
group projects trivially to $C$. It is trivial by perfectness and
centrality. The map to the descended group preserves the inclusion of
$K$, so $i$ kills $\ker p$.

## Restriction and pushout

The descended abelian quotient $Y=X/i(H)$ is locally compact and
Hausdorff. Assuming `LCASeparation`, the restrictions of its circle
characters to $K$ separate points. Compact character completeness
then gives surjectivity of restriction. For a given $z:K\to S^1$,
compose an extension with $X\to Y$ and $S^1\hookrightarrow\mathbb C^\times$.
It agrees on $K$ with $z$ followed by the same embedding. The universal
property of the pushout gives the genuine character, continuous by
the quotient topology.

Conversely a genuine character on this pushout restricts trivially to
$H$ by perfectness. On $i(\ker p)$ this says that $z$ is trivial.
Varying $z$ proves triviality of $i$ there by `CircleSeparates K`.
For the dual of a discrete group the required separation follows by
evaluation at a point where two characters differ.
