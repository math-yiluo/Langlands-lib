# Real coordinate tests for the group Casimir

The left regular derivatives in real Lie algebra directions preserve real-valuedness. Applying the imaginary-part linear map to the differentiated test gives the derivative of the identically zero imaginary part. The basis formula for the Casimir then gives the same preservation for its test action.

`ofRealLocalCoordinates` complexifies a real coordinate test and extends it to the manifold. The Casimir preserves its chart support. The test `realLocalCoordinateCasimirTest` pulls the result back to the chart and takes its real part. Extending that real coordinate test again recovers the Casimir of the original extension.
