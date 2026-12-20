# Transport of the stable label graph

`pairedLabelling` proves `PairedLabellingStatement`. The ingredients are the
single-datum label graph `IsRegularLabelling` of `RegularLabelling`, the
admissibility conditions `ToralAdmissible`, `ToralFlag` and `derivedToral` of
`ToralAlgorithm`, and the nonstandard comparison `pairedParameter` of
`PairedParameterProof`. From `PairedOrbitProof` it also uses the unique
equivalences `mapsToralOrbits_unique` and `mapsLabelOrbits_unique` and the
label comparison `orbitLabel_iff`. The source of the simultaneous question is
discussed in `PairedLabelling`.

Choose a matching of root lines. For any active set of roots, the integral
characters fixed by all its reflections map into the corresponding fixed
characters under each of the two cleared lattice maps. Indeed, the rational
reflection compatibility descends by injectivity of the integral lattices in
their rationalizations. Evaluating and cancelling the product of the two
indices shows that a vector annihilates the fixed characters on one side
exactly when its image annihilates them on the other. This works for the
saturated annihilator in arbitrary allowed characteristic.

At each step the vanishing-root test identifies the two remaining root sets.
Surjectivity of vector transport reflects strict containment of the derived
spaces. Induction now transports the whole flag, including the condition
of exhaustion at the empty list. The depths are unchanged, which gives the
denominator, ordering and lower bound tests. Transport of labels is surjective
on lists because vector transport is, and this gives both directions of
admissibility on the Levi quotients.

Restrict the unique equivalence of label orbits to admissible stable labels,
using the operator comparison in `pairedParameter`. For each regular
parameter, its prescribed label graph gives a tame orbit witnessing this
label. Transport the orbit, preserving stability and regularity. Evaluation
on a representative shows that inclusion into the separable closure
commutes with transport, and `orbitLabel_iff` transports its label. The
second prescribed graph therefore gives the required equality of labels.

Apply this argument with the same restricted equivalence in both fields.
Its injectivity gives the matching equivalence, and the depth-zero test
gives the assertions on integrality. Surjectivity of the first labelling
supplies a match for every regular parameter in the other field.
