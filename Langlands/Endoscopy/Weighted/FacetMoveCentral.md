# Transferring the rational-character constraints

The height condition in `Chart.CarriesTo` uses characters over the local
field. When a position is changed by a central displacement, one therefore
needs a way to compare the effect on rational characters in two different
fields. `OriginMove.central_transfer` is an internal consequence of the
character detection results in `FacetChartHeightProof` and the finiteness
theorem in `FacetWeightImageProof`.

Write $v$ for the difference of the two positions. Assume $v$ vanishes on
the roots and on the restrictions of rational characters of the first
chart. First suppose $v$ is invariant under transport. Extend its real
values by linearity to the rationalized character lattice. Invariance on
that space follows by tensor induction. Since the extension kills roots,
`ChartHeight.pinned_invariant` gives invariance under the pinned Galois
action. Consequently the extension kills the kernel of restriction to
the largest split subtorus. `ChartHeight.functional_eq_zero` now gives
vanishing everywhere. This proves `central_eq_zero`.

For general $v$, `central_apply_fixed` applies this result to
$$
m(x)=\sum_{g\in H}v(gx),
$$
where $H$ is the finite image of the transport on weights. Right
multiplication permutes the sum. Each summand vanishes on the roots
because the transport permutes them. The restrictions of rational
characters are fixed by transport, by `Chart.Restricts.weight_restrict`
applied to the identity inclusion. Thus $m$ vanishes on them as well.
It follows that $m=0$. At any fixed weight $x$ we have $m(x)=|H|v(x)$,
so $v(x)=0$ in $\mathbb Q$. Applying this to the rational characters of
the second chart proves the transfer. No identification between the two
groups of rational characters is required.
