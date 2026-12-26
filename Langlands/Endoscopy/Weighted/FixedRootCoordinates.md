# Integral coordinates on the fixed Levi flats

`InvariantCut.rootCoordinates` realizes the input of `LeviRootDiagram` in the
fixed spaces of a based root datum. This construction is motivated by the
restriction of absolute roots, integral spans, and real independence in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.3.1, p. 276, and the use of root bases in II.3.2, pp. 281–282. The
construction of the coordinates from the perfect pairing is internal.

## The image lattice

Let $X,Y$ be the character and cocharacter lattices and let a group act by
automorphisms of the datum. Work in finite-dimensional Euclidean coordinates
for the real cocharacters, with the real linear identification `e`. Write
$U_S$ for `inside e ρ S`, the subspace of the real fixed space cut out by
vanishing on a set $S$ of roots. `Characters.restrict` sends $x\in X$ to the
Riesz vector in $U_S$ for evaluation at $1\otimes x$. Its image $\Lambda_S$
is `Characters.lattice`. It is finitely generated as an image of $X$ and
torsion free as a subgroup of a real vector space. `Characters.basis` chooses
an integral basis indexed by `Fin n` for some $n$.

`Characters.dual` proves that any homomorphism $z:\Lambda_S\to\mathbb Z$
is given by pairing with a vector of $U_S$. Pull $z$ back to $X$ and use the
perfect pairing to obtain $y\in Y$. The roots in $S$ restrict to zero, so
the real vector of $y$ vanishes on them. Each character and all its translates
have the same restriction, since evaluation takes place on the fixed space.
Thus the vector is invariant on the integral characters, and by tensor
linearity on all rational characters. It belongs to $U_S$ and represents
$z$ on every element of the image lattice.

For any finite integral basis $b$, `combine` forms real linear combinations
of its vectors in the ambient fixed space. Pairing with the vectors given by
`dual` for the coordinate forms recovers each coefficient, proving injectivity
over the reals. `combine_repr` recovers every lattice element from its integral
coordinates.

## Application to the Levi interval

Assume the root index type lies in `Type`, the bottom set $M$ is an invariant
cut, and the full set of relative roots satisfies `GMFamily.IsRootSet`.
`fixedSpaces_sup` obtains the join formula by pulling the intersection of the
two original flats back along the inclusion of the fixed space. The full
row is `InvariantCut.row` at the top of the interval.

Orthogonal restriction of the relative root at $i$ to $U_M$ has exactly the
same pairings as the image of the corresponding absolute root. This proves
`Characters.projected`. The function `label` takes coordinates of the
projection when it belongs to the lattice, with value zero off the lattice.
The off-lattice case never occurs for the row's roots. Thus `rootCoordinates`
uses the actual projected character vectors and any chosen integral basis of
$\Lambda_M$. The construction assumes the relative root set condition and
does not address orbital induction or the grouping of bases by integral span.
