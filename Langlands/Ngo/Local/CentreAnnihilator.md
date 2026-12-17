# The connected centralizer criterion and the annihilator of the centre

`CentreAnnihilatorStatement` combines the auxiliary image formulation of
Ngô, *Le lemme fondamental pour les algèbres de Lie*, Corollary 3.9.6,
with Proposition 3.9.2 and Proposition 3.9.7, pp. 50–53. The formulation
here concerns the image on cocharacter coinvariants. Applying it to local
Picard components requires their identification with this image.

Let \(w:I\to W\) be the inertia homomorphism and \(M=Y_I\) the cocharacter
coinvariants. Write \(P\) for the image of \(M\) in the auxiliary
coinvariants. The dual of \(Y\to M\to P\) has a complex point above
\(\kappa\) exactly when \(w\) has a unique lift to the Weyl group of
`kappaRootDatum D κ` along `kappaWeyl D κ`. This is the root datum
description of the connected dual centralizer. The condition uses the
image of inertia as in the proof on p. 53. The printed containment on
p. 50 has the component group of the neutral model's Picard functor
on the left, whereas the subgroup of \(W\) used here is \(w(I)\).

For the second part, take the tame coordinates of `CentreCokernel`.
The isomorphism \(j\) from components of the fixed torus to the torsion
in \(M\) is normalized by the classes of constant fixed points. In
particular the map \(c\) from geometric centre components to \(M\) is
`centreToCoinvariants D w j`.

Write \(\mathbb D_A\) for diagonalizable duality over a ring \(A\).
The closed immersion
\(\mathbb D_A(P)\to\mathbb D_A(M)\) composes with the fixed subgroup
immersion into the dual torus to give the dual of \(Y\to P\).
It represents the kernel of \(\mathbb D_A(c)\). Explicitly, on any
test scheme over \(A\), a point of \(\mathbb D_A(M)\) lifts uniquely
through this immersion exactly when its restriction to the centre
components is trivial. This last assertion is the universal property
obtained by dualizing the cokernel in Proposition 3.9.7.
