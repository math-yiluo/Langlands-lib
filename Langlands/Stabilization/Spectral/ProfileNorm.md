# A quantitative trace norm bound from finite rank approximation

`Profile.norm_decay` combines the telescoping argument of
`Langlands.Analysis.TraceClassFiniteRankApproximation` with the finite rank
series estimate in `traceNormBounds`. Its purpose is to retain a small factor
in the bound when only the operator norm is known to decay.

Suppose $R_n$ has rank at most $B(n+1)^d$. First assume
$\|A-R_n\|\le C(n+1)^{-d-2}$. Write $A$ as the sum of $R_0$ and the
successive differences. Each difference $R_{n+1}-R_n$ has rank bounded by
$B(2^d+1)(n+1)^d$ and norm at most $2C(n+1)^{-d-2}$. Hence the products of
ranks with norms are summable. The sum starts with a contribution bounded by
$B(\|A\|+C)$, and the tail is bounded using $\sum_{n\ge0}(n+1)^{-2}$.
The operator series converges to $A$ and gives the asserted trace class
and basis bounds in `norm_approx`.

Now suppose $0\le w\le 1$, $\|A\|\le Cw^2$ and the error is at most
$C(n+1)^{-2(d+2)}$. Replace $R_n$ by zero when $w\le(n+1)^{-d-2}$.
The error in either case is at most $Cw(n+1)^{-d-2}$ and the rank bound
persists. Applying the first estimate with $Cw$ gives the trace norm bound
$$
  \left(2BC+2BC(2^d+1)\sum_{n\ge0}(n+1)^{-2}\right)w.
$$
