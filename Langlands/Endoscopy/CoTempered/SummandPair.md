# Recovering the two summands of a maximal induction

`SummandPairStatement` is a derived form of the reduction preceding and
inside Lemma 6.3.2 of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets*, arXiv:2410.13504v3,
§§6.2–6.3, pp. 105–108. It concerns the actual ranges in a chosen splitting
of the normalized induction. It uses the packet formulation of the component
group argument and makes the functorial comparison a separate hypothesis.

Fix a realized one-block presentation whose ambient pairing takes sign
values and separates occurrences. For two distinct indices over the same
inducing class, the first conclusion says that all indices over that class
are among these two. Their two inclusion ranges, in the indicated order,
give a `TwoSummands` decomposition. This conclusion allows a class with
only one constituent, in which case there is no pair to test. The underlying
count comes from `oppositeReflectionSigns` in `LocalHalvingProof`. Three
distinct indices would force three pairwise opposite signs.

If the normalization and composition identities of `PacketCoordinates.Normalized`
hold, the second conclusion gives the corresponding decomposition after
pullback by any identification of the point groups. It also gives
`TemperedSplitting`, which records the finite action and the occurrence data.
The action uses the normalizer of the presentation in the universe of the
component indices. This conclusion alone makes no temperedness assertion.

For the third conclusion, assume also that the ambient packet is
multiplicity-free and that the original packet of a swap has a separating
sign pairing. `InductionComparisons` asks, for each inducing class, for a
normalized realized one-block presentation at the original parameter, a
residual occurrence there, and a splitting of the co-tempered induction
into irreducibles indexed by those original constituents. Only the indexing
of this latter splitting is used. `DualSplits` supplies such a splitting
when the residual occurrences have been identified.

The same hypothesis asks for an `AubertModel` on the two whole inductions,
with the ordinary comparison or the comparison on the two support spaces.
Its category must be closed under retracts. Under `FullEndomorphisms`,
conjugation of the dual of a restricted intertwiner by the induction
isomorphism must yield the restriction of a full-group intertwiner. This
last compatibility matters when duality is applied on a proper subgroup.
The reason for imposing it is that the two complementary projections can
then be transported as full-group endomorphisms. Faithfulness keeps both
nonzero and multiplicity freedom determines their ranges up to order.
Splitting these projections identifies the duals of the restricted
inclusions. The conclusion `PairedInductions` includes these identifications
for the original choice of splitting, in the requested order.

This statement does not construct the duality functor, prove the analytic
normalizations, or establish the ordinary or componentwise comparison.
