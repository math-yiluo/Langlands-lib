# The three dual elements of the relative quotients

`Weil.Inner.Triangle.dual` proves the cocharacter identity needed by
[Weil.Inner.pair_mul](WeilInnerCommon.md) for the relative invariants in
Langlands–Shelstad (1987), §3.4, p. 26 and Lemma 4.1.A, p. 29.
It allows six choices, two at each index.
Maps between the two preimage tori at the same index come from conjugation,
as in `WeilInnerQuotient`. We compare the three $s_U$ on cocharacters after
clearing a common positive denominator $n$.

Write $\nu_i$ for the lifts at the three indices. In a pair $(i,j)$ the
cocharacter $m$ of the quotient satisfies $nm=r\nu_j-l\nu_i$, where the
maps include the prescribed changes of tori. In the individual coordinates
of this pair, `refl_lift` specializes `divisible_lift` from
[WeilInnerDual](WeilInnerDual.md) to identity transports. Here $\phi$
is the comparison of the preimage lattices in `IsSUElement`. Evaluation
on $n$-th roots of unity gives centrality of $\nu_i(\zeta)$ and, in
characteristic zero, the divisibility $\nu_j-\phi\nu_i=n\delta$.
Then
$$
n(m-r\delta)=r\phi\nu_i-l\nu_i.
$$
The saturation condition of `IsSUElement` gives $s_U(m-r\delta)=1$.
By the restriction along $r$, the factor contributed by $m$ is
$s_{T_j}$ evaluated on the image of $\delta$.

Choose a pinned endoscopic coordinate $y$ for the image of $\nu_1$.
`Coord` records that the current lift has pinned image $y+nd$ and records
the value on the displacement $d$. The initial displacement is zero.
`step` adds the displacement coming from $\delta$, multiplying the value
by $s_U(m)$. The pinned evaluations agree by `same_value`, using the
injectivity of the dual torus embedding. Centrality from the first pair
implies that all endoscopic roots evaluate on $y$ in $n\mathbb Z$.
Thus `move` can use `transport_coordinate` at each repeated index, where
the change in the divided displacement lies in the endoscopic coroot
lattice and has trivial evaluation. Finally `unique` cancels $n$ on the
cocharacter lattice of the last torus. Comparing the route through the
second index with the direct route gives the desired product identity.
