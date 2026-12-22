# The ambient row from the two trace presentations

`SwapTraceCatalog.comparison` adapts the character argument of the proof `starSwap` in `StarSwapProof` to an arbitrary swap. Representatives of its two classes are conjugate after exchanging the two special linear arguments. Cyclicity of trace gives equality of the two block character sums after mapping blocks by the catalog. Write each sum as the linear combination whose coefficients count occurrences. Independence gives equality of the coefficient functions and hence of the block multisets.

For a source of good parity every exchanged block still has good type. Any block in the bad part of the tempered presentation would therefore contradict its type. Counting each class on both sides gives equal finite fibers of the two index maps. The equivalences of the fibers give a single equivalence of indices, retaining all multiplicities.

For `StarPacketCase.ambientGood`, each kept block occurs as a good block and both GL blocks have the assumed good type, since there is one self-dual GL factor. The comparison thus applies to the ambient row. Its index equivalence supplies the component correspondence by the catalog law. `ambientLabelsOfTrace` and `TemperedBlockLabels.faithful` supply the label equations and faithfulness. The specified duality, weights, assignment and pairing give the other fields of `JacquetAmbient`.
