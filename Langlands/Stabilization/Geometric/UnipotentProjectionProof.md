# Proof of the projection step

`unipotentProjection` proves `UnipotentProjectionStatement`. The proof uses
`projectedRow` from `ProjectedRowProof` for each Levi separately.

In `project_lifts`, rewrite `ProjectsAt` with `projectsAt_iff`, then use
`SplitLifts.factors` to put the orbital index in product form. The weighted
terms passed to `projectedRow` are $b(y)q(y)$, including the ratio of the
orbital measure to the chosen basis distribution. This gives finiteness
of each row on the support of the restriction function $l$ and evaluates
the contraction of these rows as
$$
\sum_y l(e_y)\big(b(y)q(y)R(k_y)\big).
$$
On the raw side interchange the finite sums over $x$ and $y$. For each $y$
the result is $b(y)$ times $\rho(y)\sum_x I(y,x)p(x)$. The assumed
compatibility for this measure gives the corresponding summand above.

For the ambient group use the indicator of $\gamma$ as $l$. The contraction
then has just the term at $\gamma$, which is `fullRow`. For each proper
Levi take its adjoint restriction as $l$ to obtain `restricted`. Expand
the original elliptic coefficient by its given projection and substitute
the raw relation. The full-group term has already been evaluated. Equip
the finite Levi index type with a `Fintype` instance and interchange its
sum with the sum over $x$. Multiplying each proper identity by the Weyl
ratio gives `properRow` and finishes the equality. The two support clauses
come directly from the same applications of `project_lifts`.
