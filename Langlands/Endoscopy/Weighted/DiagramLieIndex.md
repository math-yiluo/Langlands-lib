# Representatives for the symmetric Lie product

Kottwitz, *Transfer factors for Lie algebras*, §5.7, p. 136, takes the
product over representatives of symmetric Galois orbits of roots outside
the endoscopic root system. `DiagramTransferRoots.LieIndex` selects
centralizer roots $j$ by the following three tests.

* The value of $s$ on the image of $\check j$ is different from $1$.
* The orbit contains $-j$ (`RootSymmetric`).
* One of the chosen [indivisible representatives](DiagramRootChart.md)
  restricts to $j$ or to $j/2$ (`Represents`).

The first test uses the image under the diagram's inclusion of
cocharacters. Identifying the neutral roots with those of the endoscopic
group is a separate condition on the matching data. Here `RootConjugate`
uses precomposition by an element of the Galois action on the fixed
cocharacters. The theorem `field_iff` characterizes the field of the
indivisible representative by the stabilizer of $j$. Multiplication by
$2$ cancels in the equation for stabilizing integral linear forms, just
as it does in the [symmetry test](DiagramLieOrbit.md).

## Indexing the terms

Assume characteristic zero, [the folding conditions](DiagramFolding.md)
and the sign description of the centralizer roots at $\epsilon$.
The map `index` chooses the index of an indivisible representative in
the third test. It is injective by uniqueness of the centralizer root in
that direction. If the Galois action preserves the ambient restrictions,
`mem_index_iff` shows that its image consists precisely of the symmetric
active terms. For the reverse inclusion, take the unique represented root
supplied by the coroot test and use uniqueness of the covering orbit.

For `existsUnique_lieIndex`, assume also that the action transports
centralizer roots with their corresponding coroots and preserves the
values of $s$ on the included coroots. Start with any symmetric root
with nontrivial value. Take its covering orbit, then use the inverse
Galois element to bring the root itself into the chosen direction.
The value is preserved by hypothesis. Conjugating the element that
negates the root proves symmetry there. Any two representatives of
that orbit must give the same covering index, hence agree by injectivity.
