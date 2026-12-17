# Spherical operators in the continuous terms of a KP comparison

For a compact open subgroup $U$ of a second countable topological group with Borel Haar measure, a test $f$ in the corresponding Hecke corner, and a unitary representation on a complex Hilbert space with continuous orbits, `kpUnitaryCorner` is the operator

$$v\longmapsto\int f(g)\pi(g)v\,dg.$$

These results connect the smooth action of the Hecke algebra to the operator hypotheses in `KPIntervalTwist`.

* The integrated isometric action has norm at most $\int |f(g)|\,dg$. On smooth $U$-fixed vectors, pairing the integral against every vector gives exactly the smooth corner action by `inner_cornerAction_smoothPart`.
* `HasKPCornerScalar` says that the latter smooth action is multiplication by $z$ on the whole fixed space. When the measure is invariant under inversion, `kpCorner_star_smul` gives multiplication by $\bar z$ for $f^*$. Indeed, choose one finite sample for the two adjoint actions and pair the discrepancy with itself. By the sampling identity and the assumed action of $f$, this inner product vanishes.
* `kpUnitaryCornerLetter` chooses the test or its involution according to a Boolean flag. Every $U$-fixed vector is smooth. Thus `kpUnitaryCorner_letter` gives the appropriate scalar on all such vectors.

`KPDiffuseWordExpansion.of_corner_series` applies the local results to a countable series of Haar integrals of traces of $B Y_{\ell} A$, with $Y_{\ell}$ the product of the indicated integrated operators. Fix one test per generator at each good place. Assume continuous unitary actions, interval twists at all these places, and almost everywhere both fixedness of the range of $A$ and action by the corresponding standard scalars on the smooth fixed spaces. Assume also that $BA$ is almost everywhere trace class and that its traces are integrable with summable integrals of their absolute values. The norm estimate is uniform in the family for each unstarred generator, and the action on the test range follows for either flag. Hence `of_interval_series` gives a diffuse expansion at any good place. The hypotheses on the spectral family and on the empty trace still have to be established in an application.
