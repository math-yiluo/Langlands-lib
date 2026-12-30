# Joint integrals on the selected archimedean components

This is the joint counterpart of the finite calculation in `UnipotentRepresentativeMeasures`. It implements the change of representatives in the stable sum of Arthur, *A stable trace formula I*, §1, p. 21, (1.6), for comparison to the classical orbital integrals used in regular transfer (§4, p. 64).

`archEquiv` identifies the infinite places with the nonfinite entries of the given finite set of places, assuming all infinite places belong to it. `JointTest.OnTuple` specifies a single pointwise scalar relation between two joint tests restricted to the designated tuple of components.

`JointTest.identify` takes the measure preserving maps of `Argument.identify` at all infinite places. These exist for rationally conjugate regular arguments under the common Haar normalization `UsesHaar`. The proof takes their product and reindexes it by `archEquiv`. The resulting change of variables carries the orbit points to the specified tuple, where `OnTuple` identifies the integrands. Pulling the scalar out of the integral proves the equality. This uses the full product quotient measure and allows dependence on all the infinite variables together.

`FactorChoice.OverPoint.jointValues` applies this argument to every selected pattern. For a measured choice over a point of the stable orbit family and local stable data based at that point, `jointClasses` supplies the bijection to the product of transversals and the local rational conjugacies. With the given Haar and test identities, the conclusion identifies each joint integral with the corresponding scalar multiple of the classical transfer integral. The scalar and the local transfer inputs are parameters.
