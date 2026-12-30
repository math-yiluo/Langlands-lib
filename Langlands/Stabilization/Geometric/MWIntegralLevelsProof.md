# Agreement of integral hyperspecial families outside a finite set

`Langlands.Stabilization.mwIntegralLevels` proves
[`MWIntegralLevelsStatement`](MWIntegralLevels.md). Fix a number field
\(F\), a finite set \(V\) of places and an input \(A\) with
`A.IntegralLevels`. Write \(G\) for its underlying group and \(c\) for
the chosen generators of \(F[G]\). Let \(U_c(v)\) be the set of points
of \(G(F_v)\) at which every generator in \(c\) takes a value in
\(\mathcal O_v\). This is `generatorIntegralPoints` in Lean.

## Membership for a fixed adelic point

For each generator, `eventually_atPlace_evaluation_mem` gives integrality
of its value on the component \(x_v\) of an adelic point \(x\) at almost
every finite place. There are only finitely many generators, so
`integral_at_places` uses `eventually_all` to obtain \(x_v\in U_c(v)\)
at almost every finite place. The exceptional set may depend on \(x\).

By `A.IntegralLevels`, at almost every finite place outside \(V\) the
level set is the preimage of \(U_c(v)\) under `HeightTransfer.project`.
This map is `A.coord` at a finite place. Applying it to the inverse image
of \(x_v\) under the equivalence recovers \(x_v\), proving membership in
the level set as asserted.

## Agreement uniform in the local point

Suppose \(B\) has integral levels with generators \(d\). After identifying
the triplets by the given equality, `integral_change` applies
[`eventually_generatorIntegralPoints_subset`](../../Global/AdelicRestrictedProductTest.md)
with generators \(c\) and target sets \(U_d(v)\). Its hypothesis holds
by `integral_at_places` for \(d\) and each adelic point. Its conclusion
is \(U_c(v)\subseteq U_d(v)\) at almost every finite place, with a single
exceptional set for all local points. The generation hypothesis on \(c\)
is what permits this step. In the restricted product lemma, local
counterexamples at infinitely many places could be combined with identity
components elsewhere to give an adelic point violating the hypothesis.

Exchanging \(c\) and \(d\) gives the reverse inclusion. Pulling the
resulting equality back along `project` gives equality of the two sets of
completed group points. `HEq` expresses this comparison in the original
types, which depend on the triplet.

Intersect this cofinite condition with the two cofinite descriptions of
the level sets. The finite places where agreement outside \(V\) fails
form a finite set by `eventually_cofinite`. Its image \(E\) under
`Sum.inr` is a finite set of places, and the levels agree at every finite
place outside \(V\cup E\), giving `A.AgreeOutside B E`.
