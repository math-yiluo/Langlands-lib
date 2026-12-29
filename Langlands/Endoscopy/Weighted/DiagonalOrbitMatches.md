# From simultaneous orbit expansions to coefficient matching

`OrbitMatches` is a condition on a finite lift of a section tuple and its diagonal product. Set $q$ equal to the cardinality of the constant field and $d=\lfloor m/2\rfloor\,\mathrm{projectionDegree}$ for section degree $m$. For every ambient Levi $N$ choose a face with the corresponding flat, a complex scalar $a$ and a function $f$ on the nodes. The two requirements are as follows.

* At every parameter in general position on the original row there is an orbit expansion with the extra exponent $d(|I|-|\mathrm{roots}(N)|)$. Its values at `coarseCharacter` give the original twist sums for the pullback of $f$ to the fine parameters.
* Given $a\ne 0$, at each eligible node and every parameter in general position there is a unit-labelled expansion at the top of the induced row, with the empty face. The finite abelian class group has the order of the global degree kernel. The evaluation characters are trivial on all values of the invariant on product classes. Their table entries give the induced sums for $f$.

Here the orbit expansions include the scale and counting equalities of `DiagonalOrbitTrace` and the evaluations in `DiagonalOrbitValues`. The original expansion forces $a\ne 0$. Indeed `ae_lift_inGeneralPosition` supplies a parameter in general position, and the scale equality there identifies the product of $a$ and the covolume with a nonzero factor.

Suppose $m$ is even and the retained order satisfies the prescribed finite bound. The lower discriminant cannot vanish, since this would give valuation $\top$ at the retained place. Applying `productCoefficient_of_values` and `nodeCoefficient_of_values` now proves `TraceMatches`. Finally `matchedPlaces_of_orbits` applies this implication to every tuple, branch list, represented integral parameter and finite lift in `MatchedPlaces` using the Borel structure on the real vector space. Existence of the simultaneous orbit expansions is a hypothesis.
