# Entry weights of the diagonal similitude torus

The torus acts on an upper matrix entry through the quotient of its two
corresponding diagonal entries. The additive valuation of this character is the
entry weight used in the matrix description of the positive root system in
`SimilitudePrincipalSeries`. This module computes it in the diagonal-order
lattice that parametrizes the unramified characters in Casselman's spherical
intertwining formula (Compositio Mathematica 40 (1980), §§2–3).

The similitude equation shows that the sum of the orders at antidiagonally
conjugate positions is independent of the position within a component. Thus an
entry and its antidiagonal conjugate have equal weights. Reversing the row and
column negates the weight. Antidiagonal conjugation preserves the upper entries
and the block condition because a standard Levi has reversed blocks in the
conjugate component.

For an entry with distinct endpoints, its weight on an elementary cocharacter
is a signed count. The positive multiset uses the row position and the
conjugate of the column position, omitting positions fixed by the involution.
The count at a position minus the count at its conjugate gives the weight.
The two counts cannot both be positive, so taking the nonnegative part recovers
the positive count. Consequently equality of weights up to a nonnegative
integer multiple forces the corresponding multiset equality. The multiset has
size one for an entry incident to a fixed middle position and size two otherwise.

The equal-weight classification chooses an orientation with a nonfixed row,
using the antidiagonal conjugate when necessary. A row in the positive multiset
is a row or a conjugate column of the other entry. After aligning the rows,
cancelling that position recovers the conjugate column. If both columns were
omitted, they are the unique fixed position in the component.

For doubling, the multiset sizes force a singleton and its twofold multiple.
The double has equal row and conjugate column. The singleton comes from an
entry that runs from that row to the fixed position, or from the fixed position
to the conjugate column. The diagonal-order sum relation gives the doubling
formula for these entries.
