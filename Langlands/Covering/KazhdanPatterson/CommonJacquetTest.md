# Common translated tests for Jacquet modules

`Jacquet.HasCommonTranslatedTest` means that the character distribution of an admissible representation, for the specified Haar measure, has the prescribed values on the left translates of one Schwartz–Bruhat function by the indexed elements.

`hasCommonTranslatedTest_of_iwahori` treats a finite family in a closed Levi with a simultaneous Iwahori contraction basis. Assume admissibility of the ambient representation, its ordinary Jacquet module and the twist of the latter by an open-kernel character. At the specified elements assume local character values only for the ambient representation. The theorem realizes those values multiplied by the twisting character as common translated tests for the twisted Jacquet module.

The proof adapts `characterValue_eq_of_iwahoriContractions`. On either group the distribution on a translated normalized indicator is the trace of the compressed action, by factoring the integrated action through the fixed space. The trace descent theorem `trace_compressedAction_mul_of_iwahoriContraction` identifies the ambient trace with its ordinary Jacquet counterpart for the intersection subgroup on the Levi. The Levi inclusion in the contraction hypotheses ensures that the action there preserves the fixed space.

Choose one compact open subgroup small enough for all the ambient local character neighborhoods, with Levi intersection in the twisting kernel. Each ambient test has mass one. The normalized indicator of the Levi intersection works for every translate since on its translated support the twist is constant. The last step applies `Character.distribution_twist_weightedTest`.
