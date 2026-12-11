# The determinant on the negative Harris root spaces

The proof of `HarrisNormOneIndexDenominatorStatement` computes the
commutator with the grading element entry by entry. The difference
of diagonal entries is $-1$ exactly in the last row at the
distinguished place, in columns belonging to the positive block.
Reading these entries gives a linear equivalence from the negative
grading space to the space of lower-left row vectors. Its inverse
inserts the entries and sets every other entry to zero.

For a diagonal compact point, the inverse matrix has the reciprocal
diagonal entries. Conjugation consequently scales each row coordinate
by the ratio of the last entry to the corresponding column entry.
The determinant of one minus this diagonal map is the product of
one minus these ratios.

This computation uses the signature of Harris, *Galois properties of
cohomological automorphic forms on GL(n)* (1999), equation (1.1),
printed p. 301. It realizes the negative noncompact root summand in
Labesse, *Pseudo-coefficients très cuspidaux et K-théorie* (1991),
§1, printed p. 609, by its matrix entries.
