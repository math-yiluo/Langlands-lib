# The symmetrized Harish-Chandra conormal polynomial

The variables of `harishChandraTransverseCovectorPolynomial` are evaluations
on the real Lie algebra basis vectors. They give a symmetric tensor by
substituting the corresponding generators of the symmetric algebra. In
`harishChandraSymmetricSymbol`, each basis vector is first included in the
complexified Lie algebra. `harishChandraSymmetrizedPolynomial` applies the
normalized symmetric-algebra symmetrization to this tensor.

For the real symmetric algebra, evaluation of the polynomial coordinates at
the coordinates of a covector $\xi$ agrees with the algebra homomorphism
extending $\xi$. Lean checks this on generators from the Lie algebra basis.
Precomposing this evaluation homomorphism with the symmetric-algebra map
induced by a linear map $A$ changes the covector to $\xi\circ A$. Since every
assignment of the polynomial variables comes from a covector, invariance
of the polynomial values implies invariance of the real symmetric tensor.

The real-to-complex symmetric-algebra homomorphism commutes with the adjoint
maps because they commute on the real generators. Thus the group
invariance of the conormal polynomial gives invariance of the complex
symmetric tensor. Naturality of `symmetricAlgebraSymmetrize` then gives
invariance under `adjointEnveloping`.
