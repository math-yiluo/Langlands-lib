# The group adjoint action on the enveloping center

The derivative of conjugation is a real Lie algebra map. Extending scalars to the complex tangent Lie algebra gives `complexAdjointLieHom`. The universal property gives the accompanying algebra endomorphism `adjointEnveloping` and its action on the Lie generators.

Under the inner complex adjoint hypothesis, the adjoint matrix of each group element is a finite product of exponentials of inner derivations. Each such exponential is the matrix of a Lie endomorphism whose enveloping lift fixes central elements. Composing the lifts realizes the product. Equality of the resulting matrix with the adjoint matrix identifies the Lie endomorphism with complex adjoint action, so `adjointEnveloping_fixes_center` applies to every central element.
