# Correcting the central component of a target shift

A rational move $n$ between the position $v$ of a chart and the position
$w$ of its rechart by $g$ gives bounds and a condition on rational
characters. The origin model tests integrality on **geometric** characters.
`OriginMove.exists_section` produces a tame shift $w_0$ that agrees with $w$
on the roots and on the rational characters and gives an integral section.

Write $x=g^{-1}n$ on geometric points. This point is fixed over the tame
field, since $g$ is and $n$ is rational. For a geometric character $\chi$
write $r\chi$ for its restriction in chart coordinates. `OriginMove.tame_val`
gives the tame additive function $f(\chi)=\nu(\chi(x))$.
The difference
$$
 b(\chi)=(v-w)(r\chi)-f(\chi)
$$
has tame denominators. The chart Weyl group has order dividing the ambient
Weyl group order, which is prime to the residue characteristic by the faithful
weight representation, the rank bound and `not_dvd_card_of_lattice`.
Apply `OriginMove.central_extension` to $b$ in the split pinning. Transporting
back by the weight identification gives a tame linear form $u$ killing the
roots and taking value $b(\chi)$ on $r\chi$. Put $w_0=w+u$.

For power shifts $H,J$ at $v,w_0$ the valuation of $\chi(JxH^{-1})$ is
$w_0(r\chi)+f(\chi)-v(r\chi)=0$, as verified by `OriginMove.adjust`.
As $w_0$ agrees with $w$ on roots, `OriginMove.bounds_iff` gives the second
part of the integrality test from the original move. This gives the section.
Finally `OriginMove.carriesTo` applied to this section at $w_0$ gives the
height formula at $w_0$. Comparison with the original height formula at $w$
proves the claimed equality on rational characters.
