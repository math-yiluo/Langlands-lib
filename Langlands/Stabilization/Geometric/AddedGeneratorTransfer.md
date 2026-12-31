# Transfer on generators of product rows

Arthur's *A stable trace formula I*, §8, (8.1), expresses transfer at
the added places in ordinary bounded classes. This module applies the
generator construction of `AddedPairGenerators` to a specified transfer
vector and a change of presentation. It keeps the same source tests
throughout a stable fibre.

`PairFamily.RealizesRow` asks for the transfer sum on each pair of
generators, with the coefficients reindexed by a bijection from the
splitting model to the source classes. `referenceRow` applies
`ReferenceRow.of_sum` to the range of those pairs. `move_realizes`
transports the calculation across an equality of place sets and the
induced identification of presentations.

`LinearRows.PairData` uses the presentations of the original tests at
zero. Both `directPairData` and `properPairData` have source generators
independent of the stable label. They use the measured orbital and
linear row assumptions of `directGenerators` and `properGenerators`,
respectively. In particular the proper calculation needs independence
on the finite Hecke tests. `properRows_test` records for arbitrary input
that the test on the original auxiliary group is obtained by applying
the single map chosen by `linear_match`.

For a distinguished row, `direct_realizes` applies the indexed
transfer law, assuming the indicated equality of the transfer row with
the reindexed vector. For a proper row, `proper_realizes` assumes
`AddedRow` for that vector and applies it to the matching lift of each
pure source test. These are calculations at a reference position.

For a second occurrence, `CommonOrbitals` requires equality of the
ordinary orbitals of the two auxiliary tests after pullback to a
common group, along a map of generator indices. `moves_of_orbitals`
uses this equality in each term of the common transfer sum. Together
with agreement of the source orbitals under a second class bijection
this gives `MovesGenerators` for the reference row. No transfer vector
at the second occurrence enters the hypotheses.
