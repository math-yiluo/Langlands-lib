# Block characters for all ranks in a family

`ChartCatalogStatement` relates two uses of the standard representation in
the co-tempered induction argument. The one-block calculation compares
characters at keys already in the packet table. Transitivity of induction,
as in AGIKMS §6.2, pp. 104–105, also uses the index of an intermediate group
before a parameter for it has been chosen. The latter comparison is needed
in `MiddleParametersStatement`. This is an internal compatibility result.

Fix a packet table with `PacketCoordinates`, so the blocks at the base key
are simple and distinct up to isomorphism. The representatives in
`BlockParameters` have the conjugate-dual trace formula on a single Weil
subgroup. `BlockModels` compares every matrix representation in the table
to its representative by a change of basis. `CommonGround` requires that
all these identifications of Weil groups have the same underlying map on
ground elements. The absence of a quadratic extension must agree with the
absence of a lift. We also assume the sign rule of `StandardRange.sign`,
which identifies good types when the degree decreases by an even number
within one family.

Under these hypotheses the block characters recognize the labels across
keys (`BlockTraceCatalog`). At every index with the given extension they
are linearly independent and are unchanged on enlarging the rank.
Every label fixed by conjugate duality gives a conjugate-self-dual
representation for the conjugation of that family, without a specified
parity. Good types agree at all keys in the same family and degree parity.
These last four conclusions form `PacketCoordinates.CatalogConditions`.
