# The common-strip square from simultaneous star averages

`WeilHilbertSymbol.kpStarCommonStripSquare` proves that applying the same adjacent normalized operator twice to a flat value gives that value back, for an infinite compact-finite section. It assumes conjugate star data with compact quotients and invariant probability measures, a reciprocal array of root characters, and the indicated section membership hypotheses in both directions. The original and reflected parameters must both lie in their respective strips.

## Proof

Take the standard global additive character. The global Hecke functional equation supplies finite components and self-dual Haar measures. The standard archimedean scales are one, and the theorem on additive conductor support gives the finite exceptional set. The integer rings normalize the selected local additive measures.

Choose one representative of the inverse rational swap. For each evaluation point, `kpSectionAverageCommonPlaces` gives a finite selection containing its exceptional places as well as those of the representative, the periods, both star data and the conductors. `kpStarSelectedSquare` gives a dense open set on which the average identity holds under both strip conditions at **every** representative in the lifted levels outside that selection.

The finite places form a countable set, so there are only countably many finite selections. For each selection admitting such a dense open set, choose one. By the Baire theorem their intersection is dense. This gives a single dense set of parameters on which the identity holds simultaneously at all representatives, subject to the two strip conditions.

Surjectivity of the cover map gives equality of the two star averages as functions. Injectivity of the linear equivalence from `kpFactorizableSectionsStatement_holds` then gives equality of the untwisted sections. Restoring the heights twice recovers the composed operators, since the swap squares to the identity. Finally `one_flatValue` and `flatValueCocycleAt_of_dense` extend the operator identity to the whole common strip.
