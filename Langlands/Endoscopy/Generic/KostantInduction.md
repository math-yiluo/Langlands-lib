# Proper splittings with signed transfer and the singleton branch

`KostantInductionStatement` gives a conditional form of the two packet
arguments in AGIKMS, *Local Intertwining Relations and Co-tempered A-packets
of Classical Groups*, Theorem D.1.2 and Corollary D.1.3, pp. 180–181,
with the comparison of Appendix D.3. It concerns connected classical
packets over a nonarchimedean local field of characteristic zero. Fix a
packet table, a set of keys and a family `TablePackets` on that set.
`AtMostOne` says that any nonzero Whittaker functional on a member spans
its space of Whittaker functionals.

## One nonsingleton packet

Take a tempered key with more than one connected member and a Whittaker
datum on its group. Assume `AtMostOne` at this datum. For every connected
sign with nonzero class modulo the central relations, `KostantSplits`
requires a choice of ordered factors with keys in the family, the
transfer and embedding of that choice, and the following inputs.

* Each side satisfies `LowerAt`. When its standard dimension is strictly
  smaller and it is tempered, it satisfies `AtMostOne` and `GenericAt`
  for every Whittaker datum.
* `ProductECR` holds for this split at the source datum. This is the
  character identity on matching tests, including arbitrary sums on
  the product supported in the identity components. An identity restricted
  to single matching pure tensors would leave an extra step.
* For each realization of the external products there are three table
  charts. On coordinates realizing them, `KostantInputs` supplies the
  signed ordinary coefficient, geometric and lattice inputs, finite tests
  and outer transports used by `KostantComparison`.

Then `GenericAt` holds at the chosen datum. Exactly one member has a
nonzero functional, and its pairing at that datum is identically one.

## Induction over the family

Fix table transfers for the principal branch. At every tempered singleton
and every datum assume either a trivial group with `AtMostOne`, or the
principal identity `ECR1` and `PrincipalCalibration`. At every tempered
nonsingleton and every datum require `AtMostOne` and the same splitting
conditions with the lower clauses omitted. Then every tempered key has
`UnitMultiplicity` and `GenericAt` at every datum.

The induction uses strict decrease of the standard dimension on each
side separately. It needs no inequality on the cardinality of a product
packet. It uses the character identity for each required proper splitting
at the current key. In particular this argument cannot supply those
identities in a proof where they are still unknown. It assumes no local
intertwining relation. The construction of the local inputs and the
character identities lies outside this conditional statement.
