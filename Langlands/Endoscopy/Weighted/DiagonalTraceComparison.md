# Ordinary trace inputs for the diagonal product

This reduction combines `LeviTraceExpansion`, `FineStableReconstruction` and `DiagonalPlaceComparison`. Its purpose is to specify which ordinary point counts and trace decompositions would suffice to supply the global comparison for the finite product.

For a family of measured blocks, `PeelBlocks.TraceCounts` asks at each ambient Levi for trace data and compatible node traces satisfying four equations. The original count uses the original block value on the whole set of places. The count for the trivial datum uses the ordinary whole-product values on the induced subsystems. Each count is accompanied by the decomposition over refined parameters at each central twist. The two collections share the fine traces on initial lifts. All the equations use the same $q$ and $d$.

For $q\ne 0$, `whole_of_traceCounts` first uses admission of the Levi coset to reconstruct the stable traces from the trivial-datum equations. The remaining two equations then yield the expansion at that Levi, so the whole-product comparison holds at every Levi.

`DiagonalModel.TracePlaces` imposes these hypotheses for the same transverse sections, retained order bound, branch lists and represented integral regular parameters as `PlaceComparison`. It uses the retained block together with the split place and one factor per exceptional place. Here $q$ is the cardinality of the constant field. A common natural number $d$ for the exponents may be supplied separately for each instance of the comparison. The intended value is half the degree of the twisting divisor. No formula for that degree is needed for the implication. Since the field is finite and nonempty, `placeComparison_of_tracePlaces` gives `PlaceComparison`, the comparison used by `LocalData.standard_of_placeComparison`.

The construction of trace data and the geometric proofs of their count and decomposition identities remain hypotheses, as do the local inputs used to form the factors.
