# Descent from naturality of the weight

`VirtualWeightedReductionStatement` separates two issues in
[`VirtualWeightedStatement`](VirtualWeighted.md). It retains the hypotheses on
the local field, the chambers, the lattice, the two characters and the family
of distributions. Its first conclusion states that naturality of the weight
suffices for the unique complex linear extension to the trace span. Its second
conclusion is the full level bound for every extension having the prescribed
values. This bound has no naturality hypothesis.

`TemperedOmega.atParameter` is the ordinary inducing representation twisted by
the height character at the indicated imaginary parameter. It uses the same
height coordinates, with zero origin, as the twisted trace `traceAt`.
`RationalChambers.WeightNaturality` compares any two weights satisfying
`IsWeight` for tempered data $\tau$ and $\sigma$. The parameters $s$ and $t$
may differ. Let $f$ intertwine the ordinary representations $\sigma_t$ and
$\tau_s$. For compact model sections $v$ of $\sigma$ and $w$ of $\tau$ such
that $w(k)=f(v(k))$ on the common compact subgroup, the required identity is

$$
 (W_\tau(s)w)(k)=f\big((W_\sigma(t)v)(k)\big)
$$

on that subgroup. No intertwining condition on the twisted operators is imposed.

This is an internal criterion suggested by the diagonal decomposition of
inserted traces. On each irreducible summand one can move an ordinary
intertwiner around the trace if it commutes with the weight in the displayed
sense. The criterion isolates this operator identity from the issues of
separating traces and bounding the level. It makes no assertion that
naturality itself holds.
