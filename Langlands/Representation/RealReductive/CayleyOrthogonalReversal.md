# Reversal at a second singular root

For a Cartan $t$ and a finite set $S$ of forms put $\Delta=\{\beta\}\cup S$.
`IsCompactRegularWall` requires that $\Delta$ be a positive system, that
$\beta$ be simple and absent from $S$, and that $\lambda$ be dominant,
singular on $\beta$ and regular on compact roots. It also requires analytic
integrality of $\lambda-\rho_\Delta$.

`reverseWallRoot S γ` removes $\gamma$ from $S$ and inserts $-\gamma$.
For a compact Cartan in a connected group, suppose $\gamma\in S$ is simple
in $\Delta$, is singular for $\lambda$, and has zero evaluation on the
coroot of $\beta$. Then `IsCompactRegularWall.reverse` gives the same wall
conditions after this reversal. Moreover `wallResidualSign_reverseWallRoot`
shows equality of the two residual signs. For the sign alone it suffices
that $\Delta$ be positive, $\beta\notin S$, and $\gamma\in S$ be orthogonal
to $\beta$ on the compact Cartan.

The proof extracts positivity of the adjacent chamber from
`exists_adjacent_limits_simpleWallShift`, applicable because regularity on
compact roots excludes a compact singular $\gamma$. If $\beta+\gamma$ were
a root, reflection in $\beta$ would make $\gamma-\beta$ a root. Either
choice of its positive sign contradicts simplicity of one of the original
roots. Thus no new decomposition of $\beta$ can involve $-\gamma$.
Dominance follows from the zero pairing and analytic integrality transfers
by `CuspidalWeyl.change_integral`.

For the sign, neither orientation of $\gamma$ enters `wallPairedRoots`.
The two half sums agree on the compact coroot generator of $\beta$ because
$\gamma$ vanishes there. Evaluating the residual weight at the half-period
therefore gives the same exponential.
