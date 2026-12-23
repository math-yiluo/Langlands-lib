# Single-cell flags for twisted comparisons

The target parabolic with a single block in the geometric calculation of
AGIKMS §4.3, pp. 84–86, has the full symmetric group as its Weyl group.
Consequently every permutation represents the same double coset. By
bijectivity of the parametrization by minimal representatives,
`WeylFlag.indexOne` indexes the cells by `Fin 1`.

`StableSeries.single` is the filtration from zero to the full representation.
Its sole graded quotient is canonically equivalent to the representation,
compatibly with any endomorphism. Conjugating a given intertwining equivalence
by these two identifications proves `CommonFactors.of_equiv`.

For a representation equivalence intertwining the source endomorphism with
an invertible target operator, `WeylFlag.single` uses the target representation
as the only piece, the given equivalence as projection, and the target operator
as the action on that piece. The flag is stable because its only subspaces are
zero and the whole space. The cell is whole and fixed, so the comparison of
its factors follows from the identity equivalence.
