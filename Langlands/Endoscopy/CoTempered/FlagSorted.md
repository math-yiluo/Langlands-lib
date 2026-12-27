# Refining the sorted extension

The sorted induction in AGIKMS, Theorem 6.5.1 (p. 114), admits a finer description by induction in stages. The two inducing representations of the large Levi use the same product space of general linear and residual factors, with a changed action on the translated side.

`Series.atValue` transports the value space across the equality of the actual parabolics. `Refined.source_value` recovers the fine section at an argument by undoing the large product coordinates and evaluating the inner section at the identity. `Charts.insideExtension` is the resulting change between the two inner inductions.

`Charts.innerTest_of_pure` reduces its evaluation identity to simple tensors by linear extensionality. `Charts.fine_extension` uses this identity on the slice at each outer argument. It identifies the result with the section obtained by the given fine inducing extension. Cancelling the fine chart gives `Charts.identification`, an equality of the full section equivalences. The test on the inner factors is an input. No identity of normalized operators is presumed by this calculation.
