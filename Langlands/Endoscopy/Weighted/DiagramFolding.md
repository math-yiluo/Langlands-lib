# Folded coroots and the linear factors

`DiagramFolding` records the following lattice hypotheses on the diagram.
Ambient roots with the same indivisible restriction have equal periods.
Write $o$ for an [indivisible representative](DiagramRootOrbit.md) and
$N\check\alpha$ for `o.normCoroot`, the sum of its coroot over one
period. For $j$ a root of the connected centralizer, the two fields
`single` and `double` give the last column of the table. Here $u$ is
the restriction of $\alpha$ and $g$ is the inclusion on cocharacters.

| Root $j$ | $2u$ a restricted root | $g(\check j)$ |
|---|---|---|
| $u$ | no | $N\check\alpha$ |
| $u$ | yes | $2N\check\alpha$ |
| $2u$ | yes | $N\check\alpha$ |

These are the coroot formulas of Waldspurger, *Endoscopie tordue sur un
corps local* (2006 manuscript), §3.5, pp. 30–31. The last row uses the
equality of the norms of the type 3 and type 2 coroots in §3.3, p. 28.
The module takes the period and coroot formulas as hypotheses. With the
centralizer root description `HasDiagramCentralizerRoots`, they imply
`coroot_mem` for every $j$. Indeed, every root with a half has an
indivisible half by `half_indivisible`. Each entry of the last column
belongs to the ambient coroot lattice by `norm_coroot_mem`.

## Determining the factors

Suppose the orbit representative [represents](DiagramLieOrbit.md) $j$.
`value_single` and `value_double` recover respectively $+1$ and $-1$ for
the value of the norm character at $\epsilon$. They start with an arbitrary
ambient root witnessing the centralizer root. In the first case the equal
periods identify the two norm characters on the quotient torus. In the
second case `norm_double` uses the halved period to identify them. The
sign test then gives the claimed value in the root field. In characteristic
zero, these signs distinguish the two possibilities, so `unique` follows
from injectivity of the root map and the perfect pairing.

Let $x=s(N\check\alpha)$. In the three rows the [linear term](DiagramRootProduct.md)
is active respectively for $x\ne1$, $x\notin\{1,-1\}$ and $x\ne1$.
This follows from `DiagramRootOrbit.active_iff`. The middle test is
$x^2\ne1$ in $\mathbb C^\times$. Thus `DiagramFolding.active_iff` gives
exactly $s(g(\check j))\ne1$ in all three cases. The variant
`active_iff_dualPoint` evaluates the [restricted point](DiagramDualPoint.md)
on any corresponding simply connected coroot. Finally
`active_iff_existsUnique` uses `active_root` for existence in the active
case, so the test also describes the support without a prior choice of $j$.
