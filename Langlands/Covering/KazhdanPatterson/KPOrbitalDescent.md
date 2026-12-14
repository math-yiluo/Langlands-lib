# Composing normalized orbital descent

For an algebra homomorphism $i:B\to A$, `KPOrbitalDescent i` requires that for every Haar measure on $A^\times$ there exist a Haar measure on $B^\times$ and a single transformation of Schwartz–Bruhat tests from $A$ to $B$ with the following properties. If $i(x)$ is regular in $A$, then $x$ is regular in $B$ and the map on units identifies the two stabilizers by a topological group isomorphism. The measures and tests must satisfy `KPOrbitalDescentAt` at this pair of points.

This last condition starts with a two-sided Haar measure on the ambient stabilizer and a compatible quotient measure for which all orbital integrals converge. It asks for two-sided stabilizer Haar and compatible quotient measures on the smaller side with convergence, preserving the stabilizer measure under the identification and giving equal normalized orbital integrals on every test and its transform. Normalization uses `kpLieDelta`.

`KPOrbitalDescent.comp` composes the test transformations and stabilizer equivalences. The intermediate quotient measure and convergence produced by the first descent supply the inputs to the second, so the intermediate normalized orbital integrals agree.

`kpOrbitalDescent_idempotent` proves the property for inclusion of an idempotent centralizer in a semisimple algebra with its module topology over a characteristic-zero nonarchimedean local field. The centralizer is again semisimple, giving unimodularity of its unit group. Pull the stabilizer measure back by the canonical equivalence and use existence of compatible quotient measures. The single test transformation of `kpParabolicTransfer` then gives convergence and equality.
