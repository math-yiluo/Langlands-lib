# Coordinates of an affine cameral test

An outer frame and a parameter give two invariant-ring structures on the global functions of the test. One uses the root datum of the pinning, the other the datum of the twist. `pinned_over` identifies these by the given equivalence of root data, since the frame in the pinning is obtained by composing with the induced quotient isomorphism.

Suppose a further test carries a compatible lift and is identified with $\operatorname{Spec} C$. The induced map from global functions to $C$ respects the pinned parameter by restriction of the toral lift to the invariant ring. This gives `pinnedMap`, whose spectrum recovers the restriction map in the given presentation by the adjunction for global sections.

On the cameral cover, `joint_pinned` compares simultaneous evaluation of the lift and the test functions with evaluation after this change of test. Both maps are additive, and on a pure tensor the two factors agree by the prescribed lift and the description of the coefficient map. Applying the equality to character values gives `eval_pinned` with the two maps of units associated to the affine presentation.
