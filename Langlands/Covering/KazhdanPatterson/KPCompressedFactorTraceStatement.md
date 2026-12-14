# Trace on a compressed factor

Let $H$ and $G$ act on a complex Hilbert space $E$ by commuting representations $σ$ and $π$ by bounded operators. Assume joint irreducibility for closed subspaces and unitarity of $σ$. Let $τ$ be an irreducible unitary representation of $H$ on $F$, and let $j:F\to E$ be a nonzero bounded intertwiner into $σ$.

`KPCompressedFactorTraceStatement` considers any nonzero bounded idempotent $Q$ commuting with $σ$ such that $Qπ(g)Q$ is a scalar multiple of $Q$ for each $g$. Take bounded operators $X$ on $E$ and $Y$ on $F$ with $Xj=jY$. Assume $X$ commutes with $π$ and $Q$, and $Y$ is trace class. Then $XB$ is trace class for every bounded $B$ with $QB=B$, and

$$\operatorname{tr}(XQ)=\operatorname{tr}(Y).$$

## Origin

The model is the rank-one local operator calculation in `Langlands.TraceFormula.RestrictedTensor.Trace`. This internal version allows an independently chosen irreducible occurrence at infinity, so its trace can be used uniformly as the finite idempotent varies. It requires neither an adelic product isomorphism nor self-adjointness of the idempotent. Trace class on the chosen occurrence is an input.
