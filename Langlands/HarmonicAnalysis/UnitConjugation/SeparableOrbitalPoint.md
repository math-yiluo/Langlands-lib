# Closed conjugacy orbits from a separable polynomial

`SeparableOrbitalPointStatement` concerns the map from the left stabilizer quotient
of an element of a Hausdorff topological algebra whose units form an open embedded
subspace. If a separable polynomial annihilates the element, the orbit map is a
closed embedding. The theorem `isClosedEmbedding_orbitalPoint_of_separable` proves
this assertion for an algebra that can be noncommutative.

For powers, the recursion `D₀ = 0` and `Dₙ₊₁(Y,X) = Y Dₙ(Y,X) + Xⁿ` gives
`Y Dₙ − Dₙ X = Yⁿ − Xⁿ`. Summing with the coefficients of the polynomial gives
`Y D − D X = p(Y) − p(X)` and `D(X,X) = p′(X)`. At a root `X`, a Bézout identity for
`p` and `p′` makes the latter value a unit. The divided difference stays a unit on
an open neighborhood of `X`, and its inverse gives a continuous local conjugator
on the root locus there.

The root locus is closed and contains the orbit. Apply the local conjugator at any
point of the closure of the orbit to conjugate a nearby orbit point back to that
point. This proves closedness. The same local conjugators give a continuous inverse
from the orbit to the stabilizer quotient.

This is a direct polynomial argument for the closed-orbit step in the convergence
of regular orbital integrals in Harish-Chandra, *Admissible invariant distributions
on reductive p-adic groups* (1999), Introduction, printed pp. 2–3.
