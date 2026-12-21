# Matching pinned geometric orbits under scalar extension

Let $C,C'$ be local Levi data over $F,E$ for the same based action and Levi
roots. Fix a Levi extension and a `TorusAlignment` with separable closure
map induced by an $F$-isomorphism $j:F^s\to E^s$. For regular parameters
represented by $X$ and $Y$, suppose $Y(x)=j(X(x))$ for all weights $x$.

`LocalLevi.pinnedTangent` regards the tangent of a regular Cartan element
in the split pinning as a vector of the original pinning torus with
coefficients in the separable closure. `LocalLevi.pinnedTangent_weight`
recovers $X(x)$ by evaluating the corresponding pinned character, provided
the Cartan coordinates are those of $X$.

`toralCoordinate.scalar` gives the evaluation formula for a torus identified
with a base change by an isomorphism. Pulling back the transported character
along this isomorphism cancels its inverse. The formula then follows from
`toralCoordinate.tower` with the algebra structure given by the coefficient
embedding. The weight formula of the alignment therefore gives equality of
the corresponding pinned tangent vectors after transport, since the pinned
weights exhaust the character lattice and split torus coordinates separate
vectors. This is `TorusAlignment.pinnedTangent`.

`TorusAlignment.geometric_match` proves conjugacy over $E^s$ between the
upper ordinary base vector and the scalar extension of the lower one.
Use the two families' representation properties to conjugate the base vectors
to the pinned Lie vectors. Transport the lower conjugacy using
`scalarTangent.adjoint`. Compatibility with the torus inclusions and the
pinned tangent identity identify its endpoint with that of the upper
conjugacy. Composing the upper conjugator with the inverse of the transported
one gives the claim, using `scalarTangent.rational` on the rational input.

Finally, `TorusAlignment.scalar_classes` assumes in addition that $E/F$ is
finite Galois, the Levi groups are quasisplit, the quotient maps agree
under restriction, the ambient Weyl order is invertible in $F^s$, $X$ is
torally regular and $[E:F]$ is one modulo the lower family's `scalarPeriod`
at this parameter. Apply `LocalLieFamily.scalar_classes` to the conjugacy
just proved. This gives a bijection of rational classes and, for each class,
a rational conjugacy between the chosen upper representative and the
transported lower representative. The bijection need not send the class of
the lower base vector to the class of the upper base vector.
