# Product coordinates on the split torus quotient

For a topological group $H$, a subgroup $\Lambda$ and a degree $D$ on
$\Lambda\backslash H$, `SplitCoordinates` consists of a compact second
countable Hausdorff abelian group $A$ and a homeomorphism onto
$\mathbb R\times A$. It has first coordinate $D$ and sends products of
representatives to products in the two coordinates. `part` denotes the
homomorphism from $H$ to $A$. The lemma `translate` describes right
translation in these coordinates.

`nonempty_of_section` constructs the coordinates for a second countable
abelian group when the quotient is Hausdorff, the degree is continuous and
additive with compact zero fibre, and there is a continuous homomorphic
section into $H$. Identify the left quotient with the quotient group via
`normalLeftQuotientHomeomorph`. Write $b$ for the section followed by the
projection to the quotient group. Taking $A$ to be the kernel of the
degree, the coordinate map and its inverse are
$$
 x\longmapsto (D(x),x b(D(x))^{-1}),\qquad (t,a)\longmapsto a b(t).
$$
Commutativity gives multiplicativity of the compact coordinate.

`nonempty_diagonalSplitCoordinates` specializes this construction to the
rational quotient of the determinant norm-one diagonal. The section is
`diagonalFlow`, with additivity from `splitAxis_add`. Compactness of the
zero fibre follows from `isCompact_diagonalQuotientDegree_preimage`.
