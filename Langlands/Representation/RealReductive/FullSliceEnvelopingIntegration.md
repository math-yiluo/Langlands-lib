# Enveloping differentiation of full-slice integrals

When the zero group is the whole group and the split Lie component vanishes, a slice test and a smooth compactly supported manifold test have the same underlying function. Pushing the slice Haar measure through `fullSliceEquiv` therefore identifies the integrated operators.

If a test sends a Hilbert vector into the Harish-Chandra space, applying an enveloping element to the test before integration gives the enveloping action on that Harish-Chandra vector. This follows from `smoothIntegratedManifoldTestAction_enveloping_apply` and the exponential-chart comparison `harishChandraIntoManifoldSmooth_enveloping`.
