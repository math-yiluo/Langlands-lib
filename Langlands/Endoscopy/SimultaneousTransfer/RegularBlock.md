# Elliptic inversion on the measured matching rows

This construction applies the [finite transforms](FiniteBlock.md) of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
I.4.9 (4)–(5), pp. 91–92, to the source orbital evaluations used in
I.4.12, pp. 97–98.

For a `LocalFamily`, a `RegularBlock` selects a finite set of top regular
rows including a base row. Require equality of the rational matching loci,
as many selected rows as rational conjugacy classes in the common locus,
and a permutation of these rows separating each pair of distinct columns
as in `FiniteBlock`. These are geometric and numerical assumptions on the
matches and the transfer factors. They make no assertion about orbital
integrals or images of transfer.

`RegularBlock.matrix` uses the common transversal selected by
`NormData.consistent`, the rational component indices, square roots of the
normalized absolute values of the descended determinants, and transfer
factors evaluated at the chosen lifts. Each component quotient is finite
and contains the identity class, so its index is positive. The determinants
are nonzero by descent data, and on the matching locus the factors are
units. Expanding the sums of singletons and reindexing by the subtype of
representatives proves `forward` for the actual row on any test.

For a source point in the common locus, `recover` chooses a conjugate
representative and applies the inverse transform. The coefficients of its
row in the inverse matrix are multiplied by the inverse character of the
conjugating element, by the orbital character law with coherent measures
and invariant discriminant. Summing singleton coefficients gives a finitely
supported function on the entire set of top rows. The resulting identity
holds on every source test.

`Blocks` asks that each point of `essential` belong to such a locus. Given
that coverage, `inversion_of_blocks` combines the inverse formulas with
[cuspidal detection](CuspidalSupport.md) to give `EllipticInversion` on the
local diagram. Constructing these blocks from endoscopic data remains an
input.
