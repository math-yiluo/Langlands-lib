# Maximal proper standard parabolics of the full even orthogonal group

`EvenOrthogonal.FullCut` describes the nonzero one-step cuts for the
standard flags in the convention of Atobe, Gan, Ichino, Kaletha, Mínguez
and Shin, *Local intertwining relations and co-tempered A-packets of
classical groups*, arXiv:2410.13504v3, §1.2 p. 17 and Appendix C.1
pp. 165–166 (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The following classification is derived from the flag model for
$H^m\perp\langle 2,-2d\rangle$.

For $m>0$, `size_range` gives all sizes $1\le k\le m$ and also $m+1$
exactly when $d$ is square. For $1\le k\le m$, `common_eq` identifies
the full parabolic with the stabilizer of the first $k$ isotropic
coordinates, by separating the two determinant cosets. At size $m+1$,
the two square roots give distinct terminal flags. Their parabolics lie
in SO and the reflection interchanges them (`terminal_eq`, `terminal_flip`).
In particular `last_lt_terminal` puts the connected parabolic at $k=m$
strictly below each terminal parabolic in the split case. Adding a terminal
space after the last common space leaves that connected stabilizer unchanged,
whereas the terminal parabolic alone moves under the reflection.

Every proper standard parabolic lies in one of these groups (`exists_above`).
Retain any common endpoint if there is one. Otherwise a proper flag has
a terminal space alone, since the empty flag extends to all of O and in
binary dimension every standard parabolic is the whole group. In particular
there is no proper cut for split or nonsplit binary dimension.

The groups so obtained are proper and pairwise incomparable (`proper`,
`eq_of_le`). To distinguish common cuts of sizes $k<l$, exchange the two
vectors of hyperbolic pair $k+1$ to move the larger space while fixing the
smaller one. Exchanging pairs $1$ and $k+1$ does the reverse. The first
argument with $k=0$ also proves properness. A terminal Levi can interchange
the first vector with the final isotropic direction, moving every common
space. Conversely the reflection belongs to each common stabilizer and
lies outside SO. An inclusion between distinct terminal parabolics would
reverse under reflection and imply equality.

`ClassicalTits.Even.maximal_fullP_iff` transports this argument to the
p-adic matrix group along `FullLevi.chart`. It characterizes maximal proper
members **among the standard parabolics** `Set.range fullP` by a unique
`FullCut`, including `fullP_binary` at $m=0$.
