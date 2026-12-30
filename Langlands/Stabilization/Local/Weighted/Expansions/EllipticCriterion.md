# Ellipticity tests on conjugate constituents

Mœglin–Waldspurger, vol. 1, III.2.4, p. 329, impose two conditions on the
discrete inducing data for the elliptic construction. The element must
have no nonzero fixed vector on the real quotient $\mathcal A_M/\mathcal
A_G$, and $W^0(\sigma)$ must be trivial. In the proof of (5) on p. 331,
the second condition is tested by the absence of poles at zero of the
unnormalized intertwining families for adjacent parabolics in rank one.
The converse after (7) on p. 332 uses the same tests.

`EllipticTest` records a finite-dimensional real space with its linear
automorphism and a finite list of walls, indexed by `root`. Each `Wall`
contains a weakly meromorphic operator family in one transverse complex
parameter. `Passes` expresses the fixed-vector and no-pole conditions.
Identifying these data with the quotient action and the full set of
rank-one tests for a given discrete series is an input to the application.

`Comparison` identifies each smaller quotient action with the ambient
one and matches the wall indices. Its `Splitting` at each wall consists
of surjective input projections and a finite resolution of the identity
on outputs. The operator projection identity is the one supplied by
`RankOneIntegralStatement` on a common radical. The conjugacy hypothesis
identifies the constituent operators under linear changes of the input
and output models, as for conjugation by powers of $\delta$ on p. 331.
Both identities need only hold locally on a nonempty open set for each
input. The same complex parameter is used in the matched families.

`EllipticCriterionStatement` concludes that every order bound at a wall
is equivalent to the corresponding bound on any chosen constituent.
In particular the ambient data pass the two tests if and only if that
constituent passes them.
