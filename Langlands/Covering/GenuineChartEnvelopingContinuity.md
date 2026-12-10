# Joint continuity of enveloping derivatives from lifted matrix charts

`archimedeanMatrixProjection` sends a point of the adelic cover to the
matrix of its infinite adelic projection in mixed real and complex
coordinates.

`continuous_envelopingDerivative_of_testFunctions` gives joint continuity
in the parameter and cover point for every archimedean enveloping
derivative. It assumes archimedean smoothness, a common right finite level,
and continuous families of compactly supported smooth tests that agree
with the right slices near the identity in one lifted matrix chart.

Local injectivity of the cover projection identifies nearby points of a
lifted chart with small archimedean translates. The restriction of a test,
left-translated to the point in question, therefore computes the
enveloping derivative there. A cover point near a fixed base point
decomposes into a point of this lifted chart and a small element with
trivial archimedean projection. Such an element preserves the derivative
by the common level and the local commutation of finite and archimedean
lifts. Joint continuity follows by evaluating the continuous test
function operator at the archimedean matrix coordinate.
