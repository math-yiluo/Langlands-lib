# Unramified integral points in the geometric generic fibre

Let $K$ be a nonarchimedean local field, $\Omega$ its separable closure,
$I$ the inertia subgroup and $A$ the integers of $\Omega^I$. Let $M$ be
an integral model of a group $G$ over $K$. Waldspurger, *À propos du lemme
fondamental pondéré tordu*, §5.4, p. 155 uses integral cohomology on an
unramified torus in an argument with geometric conjugation. To compare the
two groups of points, `geometricPoints` extends coefficients from $A$ to
$\Omega$ and uses the specified isomorphism of the generic fibre with $G$.

The map commutes with the [Galois action on integral points](IntegralGalois.md)
and `GaloisPoint.conjugate` by naturality of the model point equivalence.
For an affine model it is injective by [injectivity on affine
points](PeriodicAffine.md). In this case `mem_geometricPoints_iff` describes
its image in $G(\Omega)$ by the two conditions

* the point has integral coordinates for $M$,
* the point is fixed by every element of $I$.

Indeed a scalar belongs to the image of $A$ exactly when it is integral
over the ground integers and fixed by inertia. This follows from the
fixed field description and reflection of integrality under field
embeddings. For the forward implication on points, apply the integral
model coordinate criterion to the image subalgebra of $A$ and use
triviality of the inertia action on $A$. Conversely, invariance of a point
makes every generic model coordinate invariant, so each such coordinate
lies in the image subalgebra. The [integral model lifting
lemma](../../GroupScheme/LocalUnramifiedIntegralCocycle.md) gives a point
over that subalgebra. Transporting it along the inverse of the inclusion
onto its image gives the required point over $A$.
