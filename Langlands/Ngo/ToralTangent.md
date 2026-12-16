# Character differentials on the split torus

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111
(2010), §1.1, pp. 8–9, uses the Lie algebra of the split maximal torus in
the restriction map. Section 1.10, p. 20, forms the discriminant from the
differentials of roots. The comparison here spells out how to interpret these
linear forms in the symmetric algebra of the character lattice.

Let $T$ be a commutative group scheme over a field $k$ and $A$ a commutative
$k$-algebra. A point $\xi$ of `lieKernel T.toGrp A` is a point of $T$ over
$A[\varepsilon]/(\varepsilon^2)$ reducing to the identity. Hence for every
character $\chi$ the unit $\chi(\xi)$ has constant term $1$. Write $X$ for
the character lattice. `IsToralTangent ξ x` requires the $k$-algebra map
$x:\operatorname{Sym}_k(k\otimes_{\mathbb Z} X)\to A$ to satisfy

$$
 x(1\otimes\chi)=[\varepsilon]\,\chi(\xi)
$$

for every character, with the generator on the left understood via
`toralLinear`. The right side uses `Lie.characterValue` and the second
projection of the dual number.

`IsToralTangent.unique` proves uniqueness of $x$ by extensionality on these
generators. `IsToralTangent.cocharacter` applies the cocharacter tangent
calculation in `Langlands.GroupScheme.Lie.CocharacterTangent` to identify
the value at the tangent of a cocharacter $y$ with the image in $k$ of
$\langle\chi,y\rangle$.

`ToralTangentStatement` asks for a family of bijections $\xi\mapsto x$ for
split tori, satisfying the displayed rule and commuting with every map of
test algebras. This formulation reflects the elementary description of
points of a split torus by homomorphisms from its character lattice to the
units. On the kernel of reduction, multiplication of units adds their
infinitesimal coefficients. The statement uses no characteristic bound.
