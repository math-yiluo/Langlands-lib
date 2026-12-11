# Local trace of a full slice tensoring projector

`fullSliceRightEnvelopingTest` differentiates a smooth compact manifold
test by the right enveloping action and views it as a full slice test.
The chart enveloping map carries a central element to a central element
because the map is surjective.

`integral_fullSliceEnvelopingTest_mul_of_eqOn` uses the support of the
left derivative to replace a density by a smooth representative that
agrees on the test support. It pushes forward the full slice Haar
measure, transposes the central action in the manifold test pairing,
and pulls back the integral.

`hasTraceOn_of_localTensorCharacter` applies this identity to the trace
of a tensoring projector image. The test is supported in a set where
the smooth representative agrees with the product of the seed character
and the finite-dimensional character. The trace is paired with the right
central derivative of that representative on this set.
