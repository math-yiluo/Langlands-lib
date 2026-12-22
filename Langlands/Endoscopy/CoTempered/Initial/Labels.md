# Comparing the residual tempered labels

`TemperedBlockLabels.faithful` applies the trace catalog to two blocks with equal labels. Agreement in ground coordinates identifies the Weil elements. The two simple Weil representations have the same singleton constituent, so `initialWeilMatch` and cyclicity of trace give the same trace. Equality of lengths identifies the remaining factor.

For the odd residual generator of good type, `InitialOrdinary.residualLabel` uses the occurrence in `StarKeyData.oddGood`. The matrix formula for the Deligne tensor gives a product of traces by summing over the product of the index sets. In the common Weil coordinates `matchLabel` now identifies the distinguished Weil class and Deligne length. The latter is one by the GL hypothesis in the marked case, and the table length is positive.
