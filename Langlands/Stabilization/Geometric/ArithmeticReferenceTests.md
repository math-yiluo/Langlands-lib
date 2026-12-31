# Reference tests at one added place

In Arthur's *A stable trace formula III*, Lemma 2.1 and §9, pp. 128–131,
one uses the unipotent comparison to return to the original set of
places. At an added finite place the ordinary and stable terms involve
the two parts of the splitting calculation in *A stable trace formula I*,
§8, (8.1)–(8.2). This module combines the two calculations needed to
apply `WeylTests` at that place. `UnipotentWeylGenerators` treats the
original test functions and `ArithmeticWeylRows` treats the added
coordinates.

`OmittedSupport` concerns the terms outside the chosen positions. It
uses the zero test to check the presence of an image, a condition
independent of the test by `same_absence`. For a proper position with a
representative ramified at the added place it requires an arithmetic
comparison with the same setting and global elliptic class. For a flag
outside the range of the group positions it requires either exclusion
by stable support or an arithmetic flag with ramified Levi datum.
Both requirements apply only when the image is present.

`IdentityFamily.ReferenceTests` takes one normalized comparison, its
fibres and common pullbacks, and an orbital action for each ready
enlargement on a cofinite set of places of each identity case. It
requires product rows agreeing with the chosen presentations at zero,
linear tests, the generator comparisons and detection of `Products.Generators`,
`OmittedSupport`, and `References` for every original Weyl class.
The latter include normalization at representatives, transport on
generators, and product and flag comparisons for each visible index.
These data are hypotheses.

`weyl_of_references` also assumes the conjugacy measure statement.
It excludes the finitely many places of the original level and uses
the level equality of the identity case to identify the enlargement.
The original and auxiliary memberships follow from `IdentityFamily.members`.
`Generators.span_of_arithmetic` now gives the spanning conclusion for
the common blocks. On those same blocks `References.localRows` and
`LocalRows.measurements` give the required measurements class by class.
The two conclusions together give `WeylTests`.
