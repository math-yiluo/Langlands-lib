# Rational polarizations under rational isomorphisms

`RationalIsoPolarizationPullbackStatement` concerns two abelian varieties
$A$ and $B$ over an algebraically closed field $k$ of arbitrary characteristic.
Fix `P : Prerequisites` and choose dual witnesses `WA` and `WB` independently.
Let $e$ be an isomorphism from $A$ to $B$ in the rationalized category.
For $f\in\operatorname{Hom}^0(B,B^\vee)$ suppose some positive integer
multiple of $f$ is the image of an integral polarization on $B$. Then some
positive integer multiple of
$$
e^\vee \circ f \circ e \in \operatorname{Hom}^0(A,A^\vee)
$$
is the image of an integral polarization on $A$. Here `WA.rationalPullback P WB e.hom f`
uses the rational dual map from the dual chosen by `WB` to the one chosen by `WA`.
There is no invertibility hypothesis in $k$ on any denominator.

This internal consequence of the integral pullback law
`isPolarization_integralDualPullbackHom` extends the automorphism case of
`RationalPolarizationLawsStatement`. Clearing the denominators of $e$ and
its inverse gives integral maps with both composites equal to a nonzero
multiplication map. The multiplication isogeny theorem and the finite-kernel
criterion for surjective homomorphisms give the isogeny required for pullback.
`dualIntegralInverseData` gives the same argument for the actual dual map.
The denominator used for $e$ enters twice, once on each side of $f$.
