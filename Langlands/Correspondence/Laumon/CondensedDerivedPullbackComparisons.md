# Derived inverse image and extension by zero for condensed coefficients

`derivedOpenExtensionPullbackIso` compares pullback followed by extension by zero with
extension by zero followed by pullback in a cartesian square of schemes with open vertical
immersions. It applies to unbounded derived categories of pro-étale module objects over a
commutative condensed coefficient ring.

On module objects the comparison is the left mate of the pullback composition isomorphism.
The source open adjunction has invertible unit by full faithfulness of extension by zero.
Base change on abelian pro-étale sheaves shows that the underlying sheaf of the pullback of a
zero extension is again in the essential image of extension by zero. The same essential
image criterion for module objects makes the target open adjunction's counit invertible
there. The mate is therefore an isomorphism. The exact functors induce the derived
comparison degreewise, using exactness of inverse image.

`derivedLowerStarIsoInversePullback` uses the composition and identity isomorphisms of
derived inverse image to make pullbacks along the two directions of a scheme isomorphism
inverse equivalences. Uniqueness of the right adjoint identifies the inverse pullback with
the derived direct image.

These are the functorial comparisons used in the arithmetic generic fibre computation.
[Laumon 1987, proof of (2.5.3.1), printed p. 166](https://www.numdam.org/item/PMIHES_1987__65__131_0/)
