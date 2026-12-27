# Inner conjugation on unipotent forms

Arthur, *A stable trace formula II. Global descent formulas*, §1, pp. 11–12,
uses the component orbit of a unipotent distribution in (1.4). The space
can include nonorbital distributions as on pp. 16–17. The following is a
consequence of the [ordinary germ transport hypotheses](GermTransport.md)
and the [measure convention](../OrbitalLift.md) of *A stable trace
formula I. General expansions*, §1, (1.4), pp. 18–19.

Fix a Jordan slice with local descendant component $k$, at a finite set
$S$ of places of a number field. The geometric tests include the condition
that $S$ contains all infinite places. Write $M$ for the height subgroup
in this component. For $g\in M$, compare two tests $f,t$ such that
$t(a)=f(gag^{-1})$ on $M$. No condition on their values on the other
components is needed. `InnerClosedAt U k` says that for every $g$ and $f$
such a $t$ exists in the given space of tests $U$.

`RegularPoint.ordinary_inner` uses the regular normalization of the
descendant basis. A lift representing the ordinary orbit of a regular
point on $k$ is on that same component. Right invariance of its quotient
measure gives equality of the two ordinary orbital integrals by
`orbitalIntegral_conjugate_function`. Cancelling their common nonzero
lift-to-basis ratio gives equality of the normalized ordinary forms.

`LocalDescendant.inner_tests` treats a local lift in the kernel of the
projection to rational components. The identification of that kernel
with the descendant points and a central height correction realize its
action by a single $g\in M$. Conjugation by $g$ preserves $M$ and its
complement, so the condition on $t$ above is equivalent to `ConjugateTest`
for the [extension by zero](InvariantOrbit.md).

Given ordinary `GermTransport`, the equality at every regular sample gives
equality of descendant germs. The detection hypothesis then gives equality
on every invariant unipotent basis form over $k$, proving
`JordanSlice.GermTransport.inner`.

`ConjugationCompatible.innerClosedAt` applies closure under lifted
conjugation to the lift given by the image of $g$ under the point
isomorphism. Restricting the resulting test to $M$ gives the required
pullback. Conversely, if the local rational component group is trivial,
every lift is in the kernel. In this case `inner_tests` turns
`InnerClosedAt` into closure under all lifted conjugations. The preceding
invariance fixes each unipotent index, giving the other two clauses of
`ConjugationCompatible`. This proves `compatible_iff_of_subsingleton`.
If the full centralizers in the quotient are connected at all places of
$S$, the component group condition follows and `compatible_of_connected`
applies. In the quarter-turn example the connectedness input
is supplied by `TrivialQuotient.connected_at` applied to the explicit
centralizer embedding, as in [ModelLabels](SL2Pair/ModelLabels.md).
