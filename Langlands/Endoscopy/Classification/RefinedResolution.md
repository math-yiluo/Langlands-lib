# Resolutions from inducing a residual splitting in stages

This internal construction supplies the two resolutions of `PresentationResolution` when one family comes from splitting the residual factor of another. It uses the actual induced inclusions and projections of `InducedSummands`.

## From indexed splittings to two resolutions

Let $\rho_k$ and $\pi_j$ be two finite families for one group. Suppose $\pi_j$ is split as the sum of $\rho_{e(j,b)}$ for $b\in Y_j$, where $e$ identifies the disjoint union of the $Y_j$ with the first index set. `TwoResolutions.ofSplittings` places the inclusion and projection of $b$ in the entry $(e(j,b),j)$ and uses zero maps in the other columns of this row. Reindexing functions by $e$ keeps the source spaces attached to their occurrences.

The sum of the composites on a given source reduces to the retraction equation in its unique column. On a given target, rewriting the sum over the disjoint union eliminates every other column and leaves the completeness equation of that splitting. `ofSplittings_commutes` proves that compatibility of the forward maps with endomorphisms reduces to compatibility on the specified inclusions. Every other entry is zero.

## Induction in stages

Suppose now that the residual representations $\beta_j$ split into the $\alpha_{e(j,b)}$. Fix an outer GL representation $\sigma$ and a parabolic model $P$. Assume given equivariant equivalences from $I_P(\sigma\boxtimes\beta_j)$ to $\pi_j$. `Summands.along` transports a splitting across such an equivalence by composing the inclusion with the equivalence and the projection with its inverse. `stageResolution` uses this operation after lifting each residual splitting through the tensor product and parabolic induction. It constructs the resolutions between $I_P(\sigma\boxtimes\alpha_k)$ and $\pi_j$.

`stageResolution_scalar` treats endomorphisms on $\beta_j$ acting by $z_{e(j,b)}$ on the residual inclusions. If the given equivalences carry the induced endomorphisms to $S_j$, then the forward maps intertwine the scalars $z_k$ with $S_j$. The proof applies `induceResidual_scalar` on the nonzero entries and uses the preceding compatibility criterion. The stage equivalences and their compatibility with the indicated endomorphisms remain assumptions.
