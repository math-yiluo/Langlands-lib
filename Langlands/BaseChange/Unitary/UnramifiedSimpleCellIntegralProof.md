# Finite expansion of the simple integral

The support argument for the intertwining integral in Casselman (1980), §3,
printed p. 397, gives a finite expression before the normalization of Keys
(1982), §2, printed p. 398. The proof in `unramifiedSimpleCellIntegral_of_geometry`
uses the two-cell description and the Iwasawa decomposition.

Fix the locally constant function on the level. Index a family by all pairs
of a character and an induced vector restricting to that function. At each
radical element evaluate the entire family on the translated cell, giving a
single function with values in a space of tuples. One Iwasawa factorization
at the point works throughout a neighborhood because the level is open.
The level function is locally constant, so the tuple is locally constant too.
Each tuple is a fixed scalar times the family of character values at a single
Levi element, by the covariance of normalized induction.

For a nonempty family the level support is disjoint from the Borel by
covariance and vanishing at the identity. It is closed in the compact level.
Its intersection with the cell is compact because the union of the cell and
the Borel is closed. Pull back under the cell embedding and project onto the
radical. The resulting compact set contains the support of the tuple function
by Iwasawa decomposition. That support is closed, hence compact. For the
empty family the function is zero.

`integrate_character_values` puts the discrete topology on the space of
tuples to obtain finitely many nonzero values on this support. Integrating
the indicators of the corresponding compact fibers gives absolute
integrability in each coordinate and the claimed character expansion.

`unramifiedSimpleCellIntegral` applies this argument with
`unramifiedBorelIwasawaDecomposition` and `unramifiedSimpleCellGeometry`
for the given rational model.
