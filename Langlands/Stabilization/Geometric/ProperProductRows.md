# Linear rows at a proper Levi position

In the use of Arthur's *A stable trace formula I*, §8, (8.1),
at an enlarged level, the auxiliary space carrying the added transfer
must correspond to the same proper datum as the test at the original
places. This module specializes `UnipotentLinearRows` and
`AddedGeneratorTransfer` to that situation.

`ProperProduct` takes a proper class at the original level, a realized
transfer for its representative, and a `RealizedTransfer.Level` at
the enlarged level. It includes indexed products on both sides,
coefficient families and `Realizes` for the two level restriction
maps on each side and the two units. The hypotheses also include
local transfer, surjectivity of the original source map, the two
product row identities, the dimension and principal statements used
to form the auxiliary transfers, toral images at both levels, and
coverage, stable tensor compatibility and inclusion of the finite
Hecke tests on the auxiliary side.

`ProperLift` has a single constructor. Its indices identify the
source enlargement, the auxiliary transfer of the enlarged entry
and the enlarged auxiliary coefficient family with the ones in use.
In particular the auxiliary image is the actual image of that entry.
Existence of such an identification is required when applying the
construction to a proper position.

Given coverage, measures and linear independence on the finite
source tests, `ProperLift.rows` and `ProperLift.pairs` apply
`properRows` and `properPairData` on the realization. For a stable
elliptic index at the unipotent part, `HasRow` asks for `AddedRow`
on the projected added coordinate. `realizes` applies this transfer
on the generator pairs. For any nonzero vector satisfying `HasRow`,
`extra` gives membership in the extra domain of the zero test by
`properRows_of_row`.

At a position consisting of a Levi and a proper index,
`ProductData.properRows` uses the coverage and part of the given
product data. `properPairs` supplies its added generators.
`proper_test` identifies the original test with the result of the
linear match selected once for the realization. `proper_atTest`
applies this equality after restriction of the ambient test and
transport along the equality of original place sets.
