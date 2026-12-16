# The cuspidal source action in determinant norm one coordinates

For a cuspidal realization $S$ trivial on the split centre, `kpSourceAction`
restricts `kpLinearClosureAction` to the determinant norm one matrices, via
the adelic general linear group equivalence. Its space is the closure of the
realization inside the canonical automorphic Hilbert space. Isometry and
continuity of orbit maps follow from the corresponding ambient action.

* `rational` proves that central rational elements act trivially. On the
  ambient space `kpTraceLinearUnitary` intertwines the action with right
  translation on a left quotient. For such an element this translation
  agrees with left multiplication by an element of the quotient subgroup.
* `single` identifies the action of a single finite matrix inserted in the
  restricted product and normalized to determinant norm one. The coordinate
  change is `adicComparison`. The formula `kpTraceLinearCoordinate.single`
  identifies the unnormalized adelic matrix, and `kpTraceLinearAction.split`
  removes the scalar correction from the action.
* `separates` applies `kpLinearTestPlace_separates` after this identification.
  A continuous isomorphism from the finite completion to the absolute value
  model agreeing with the two field embeddings must equal the inverse of
  `adicComparison`, by density. Hence occurrences of the specified local
  component separate bounded operators also in the normalized model.
* `traceValue` starts with a restricted product for the full central average
  and an ordinary trace class cut operator. `IsLinearProduct.quotient` yields
  the product on the restricted product quotient. The integral formula on
  the source follows by `kpCut_orthogonalCompression`, and trace class passes
  to the compression by `operatorTrace_orthogonalCompression_add`. This gives
  `HasKPTraceValue` for exactly the trace of `kpLinearCompression` with the
  pushforward of the norm one Haar measure.
