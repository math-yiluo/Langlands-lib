# The shift of large simple root balls under conjugation

`HeightShift.preimage` uses the height part of the simple root ball description. Write
$h(g)$ for the simple root applied to the valuation of the torus projection in an
Iwasawa decomposition. The level kernel condition makes this independent of the
chosen decomposition and locally constant. On the chart $s^{-1}x$ it equals $2d(x)$
by the coroot pairing.

For fixed torus element $m$ the difference $h(gm)-h(g)$ is left Borel invariant and
agrees with the root valuation of $m$ on the Borel. Its exceptional set in the
compact level is closed and misses the Borel. `outside` uses the closed two-cell
union and the embedding of the simple cell to project this exceptional set on the
cell to a compact subset of the root group.

Apply this assertion to $m^{-1}$ and use the sign change of the root under reflection
for the factor $s^{-1}ms$. If the root valuation of $m$ is $r\ge 0$, conjugation by
$m$ subtracts $r$ from $d$ away from a compact set. On that set and its conjugate,
continuity bounds the heights. Thus for every sufficiently large $n$ the preimage
of the ball of index $n$ is exactly the ball of index $n+r$.
