# Proof of the descent criterion and level bound

`virtualWeightedReduction` proves the two conclusions of
[`VirtualWeightedReductionStatement`](VirtualWeightedReduction.md).

For the extension take the compact realizations supplied by the weighted
family. The identity `sectionMap_eval` and the two `SameRestriction`
properties give `sectionMap_compact`. Thus on the common compact subgroup the
induced intertwiner applies the original intertwiner to the section values.
`WeightNaturality` applied to a section and its image now identifies the two
orders of applying the weight and this induced map on that subgroup. Their
difference vanishes everywhere by `section_eq_zero_of_compact`.

This is the operator equality used in
[`weighted_extension_of_naturality`](WeightedInsertion.md). Its trace argument
uses [separation by the Hecke corner](TraceSeparation.md) and
[descent through irreducible summands](TraceDescent.md). The second conclusion
is the independent [uniform level argument](VirtualWeightedLevel.md), applied
directly to the given family. Only the first conclusion uses naturality.
