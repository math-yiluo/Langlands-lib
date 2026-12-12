# Product tests for the radial Casimir

`fixedParameterProductTestCLM` pairs an orbit test with a fixed-parameter test by multiplying the two factors. A derivative in a fixed direction differentiates only the second factor.

When the chart density is \(j(x)\sigma(Y)\), `fixedParameterDensityCasimirTest_fixedParameterProductTestCLM` identifies the result of the chart operator on a product test. The orbit test is multiplied by \(j\). The slice test is acted on by `fixedLieAlgebraDensityCasimirTest`, the divergence of its quadratic gradient times \(\sigma\).
