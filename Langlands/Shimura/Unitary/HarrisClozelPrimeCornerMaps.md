# Matched corner maps at a rational prime

`PrimeTests F r q` is the product of rational spherical Hecke algebras for the completions of $F$ above $q$, taken as a multiplicative monoid. This domain is independent of the choice of chart. `invertPrimeTests` inverts the argument at each completion.

For a chart and fixed compact open levels, `PrimeCornerMaps` records monoid maps into each division corner and into the unitary corner. They take inversion to the star operation. Products of the upper evaluations separate tuples of complex algebra characters. The matching field gives stable matching of the regrouped upper test and the lower test for the indicated volume and invariance conditions. The base change field uses equality of evaluations on all tuples, scalar actions on nonzero fixed spaces, admissibility and irreducibility on the unitary side, and split local transfers on the division side to deduce unramified base change.

## Origin

`nonempty_primeCornerMaps` combines the constructions of `HarrisClozelTupleMatching` and `HarrisClozelTupleBaseChange`. It assumes the unitary spherical fundamental lemma and spherical base change existence, unramifiedness, agreement of levels with the chart, and unit volumes. After writing the place as a rational prime place and substituting the levels, it uses `splitTupleCorner` at each projection and `unitaryTupleCorner` on the product. Inversion follows from pullback and transfer compatibility with inversion and `rationalCorner_inv`. Separation uses `tupleCharacter_injective` and `splitCharacter_injective`. The last two fields follow from `isMatchingAt_tuple` and `isUnramifiedBaseChange_of_tuple_eq`.
