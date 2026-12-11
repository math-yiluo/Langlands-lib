# Enveloping differentiation of full slice tests

When the norm-one group is the whole group and the split Lie component is zero, `fullSliceManifoldTest` uses `mem_testFunction_of_fullSlice` to identify a slice test with a smooth compactly supported function. `chartEnvelopingHom` extends `complexChartLieHom` to the enveloping algebras. `fullSliceEnvelopingTest` uses this map to transport manifold left regular differentiation to the slice tests.

`integratedOperator_envelopingTest_apply_of_fullSlice` pushes the slice Haar measure to the group by `fullSliceEquiv` and applies `smoothIntegratedManifoldTestAction_enveloping_apply`. On a vector in the Harish-Chandra space, the smooth-vector action agrees with the Harish-Chandra action. For each Lie generator, the chain rule in the identity exponential chart identifies the tangent derivative with the derivative along the exponential curve. Enveloping algebra induction extends the equality from the generators.
