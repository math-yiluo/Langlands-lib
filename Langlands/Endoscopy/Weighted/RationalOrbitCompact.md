# A common compact subgroup for rational orbit cells

`RationalOrbitLevels` transports the centralizer of a rational orbit representative
into the commutative geometric centralizer $J$. This module derives independence
of the transported maximal compact from the rational class, under explicit
descent and topology hypotheses on group elements.

Write $i:J\to G$ for the centralizer embedding, $e$ for extension, $F$ for
Frobenius and $t$ for a transporter. The subgroup `rationalCenter` consists of
those $a$ with $F(i(a))=i(a)$. The defect $tF(t)^{-1}$ belongs to $i(J)$,
so commutativity gives
$$
t^{-1}i(a)t=F(t)^{-1}i(a)F(t).
$$
Thus $t^{-1}i(a)t$ is fixed precisely when $a$ belongs to `rationalCenter`.
The transported rational stabilizer lies in this subgroup. If all fixed group
elements descend, the conjugate of any such $i(a)$ has the form $e(g)$.
The action on the lifted point and injectivity of the lift show that $g$ fixes
the rational representative. This proves equality of the two subgroups in
`conjugate_range`.

Suppose also that $G$ is a topological group and $e$ is a topological embedding.
The composite of transport with $i$ is a topological embedding on the rational
stabilizer by the formula $z\mapsto t e(z)t^{-1}$. Therefore a subgroup of
`rationalCenter` with compact image in $G$ pulls back to a compact subgroup of
the rational stabilizer. The maximality property in the unit coset model places
this pullback in its designated compact. Mapping forward, `compact_le` gives
containment in `transportedCompact`. This last subgroup itself has compact
image by continuity, so applying the containment in both directions proves
`transportedCompact_eq` for any two class representatives with unit coset models.
