# Regular support of contracting principal-level double cosets

`charpoly_separable_of_mem_principalLevel_torus_pow` treats a diagonal whose entries
are powers of a uniformizer with strictly decreasing exponents. A positive power
multiplies each exponent by the same positive integer and preserves strictness.
The first principal congruence subgroup lies in the subgroup whose reduction is
diagonal. The untwisted specialization of
`regularElementary_doubleCoset_eq_twistedDiagonalSaturation` identifies that
larger double coset with the compact conjugation saturation of the diagonal
times the Levi level. The resulting diagonals have the prescribed valuations.
Distinct valuations give distinct entries and hence a separable characteristic
polynomial.

Labesse defines elementary support through compact conjugation saturation in
*Fonctions élémentaires et lemme fondamental pour le changement de base stable*,
§2, p. 520. The remarks on p. 522 discuss the regular split case.

`isIwahoriContraction_torus_principalLevel` applies the diagonal contraction
criterion to the singleton blocks. The multiplicative valuations of the diagonal
entries are strictly increasing because the uniformizer has valuation below one.
These are the contraction conditions for Casselman's double-coset multiplication
(1995 draft, Lemma 4.1.5).
