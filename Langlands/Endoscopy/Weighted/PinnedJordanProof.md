# From topological Jordan decomposition to the pinned chart

`pinnedJordanOfTwistedJordan` deduces
[`PinnedJordanStatement`](PinnedJordan.md) from `TwistedJordanStatement`. This is the group calculation for Waldspurger,
*À propos du lemme fondamental pondéré tordu*, §4.2, p. 142.

`chartTopology` supplies the topology, the open subgroup of topologically
unipotent elements and the closed embedding into the semidirect product.
`twistedPower` identifies the translations and gives the rational
prime-to-$p$ power. The general decomposition therefore supplies existence,
uniqueness, equivariance and the centralizer identity.

For a compatible subgroup $K$, the last part of `twistedPower` places the
$ab$-th power in the embedded $K$ when the original coordinate lies in
$K$. For closed $K$ the subgroup test in `TwistedJordanStatement` gives
$u\in K$. The identity $c(\delta)=u c(\eta)$ for inverse chart coordinates
then gives $c(\eta)\in K$.

For a unit with the prescribed origin, nonvanishing of its indicator puts
the inverse chart coordinate in $K$. The same power therefore proves
compactness by `chartTopology`, and `jordanSupport` gives the assertions
on the two factors. The remaining support formula is the second part of
`jordanSupport` and applies with any unit containing $\eta$.

Applying this reduction to `twistedJordan` gives `pinnedJordan`.
