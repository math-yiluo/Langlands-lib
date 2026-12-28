# One shorter induction through the negative segment

`MixedBlockExchangeStatement` reduces the single exchange in `MixedShortExchange.Step` to a general linear equivalence and the geometry of induction in stages. This is an internal step in the reordering for [AGIKMS, Theorem C.4.4(2), pp. 175–176](https://arxiv.org/abs/2410.13504v3), used in §7.6, step (c). The intended ranks $n,m$ are $(d-2)\dim\rho$ and $(d-1)\dim\rho$.

Assume `MixedTwoStagesStatement` and the tower axioms. An empty interior is allowed when $n=0$ and $I$ is the identity. Otherwise use a fixed smooth rank-$n$ representation $S$ whose inductions give the columns of $I$ and a smooth rank-$m$ representation $Y$. Both ranks must admit upward induction over every group. In each of the two orders, `Groups` requires a listed parabolic of combined rank and a compatible common refinement for every listed consecutive pair. Assume the linear products of $S,Y$ and $Y,S$ in these two charts are equivalent.

Then for every listed rank-$m$ induction there are rank-$n$ inductions on both sides, each giving the columns of $I$, and a new listed rank-$m$ induction completing the square. The two composite inductions are equivalent on every smooth residual input. The empty interior uses the identity alternative of `Step`. This result leaves the linear equivalence and the parabolic geometry as explicit hypotheses.
