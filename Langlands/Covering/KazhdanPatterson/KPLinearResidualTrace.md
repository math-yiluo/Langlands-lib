# The residual summand of the ordinary trace

On the canonical positive-centre quotient, let $D$ be the discrete
spectrum and $C$ the full cuspidal subspace for the chosen parabolic
criterion. Define `kpResidualSpace` by

$$ Z=D\cap C^\perp. $$

It is closed and invariant. Indeed, $D$ is the closed span of irreducible
subrepresentations, and unitarity carries invariance of $C$ to that of
its orthogonal complement. For an affine structure morphism,
`kpCuspidal_le_discrete` uses the canonical cuspidal discrete
decomposition. Each irreducible summand belongs to the discrete
spectrum, hence so does the closure of their sum.

For an adelic test let $A$ be its canonical integrated action. The
orthogonal projections onto $C$ and $Z$ commute with the action by
invariance and unitarity, hence commute with $A$ by integration. Each
$x\in D$ has residual projection $x-P_C x$. Consequently the compression
of $A$ to $D$ is the sum of the compressions to $C$ and $Z$ extended by
zero within $D$. Each extension has the form of a bounded inclusion
times a compression times a bounded projection, so preserves trace class.
`kpDiscrete_traceClass_of_residual` uses the cuspidal trace-class theorem
`kpCanonicalCuspidalCompression_traceClass` to leave only the hypothesis
of trace class on $Z$.

For the general linear group, `kpResidualLevelTensor` compresses the
adelic test operator of `kpAmbientLevelTensor` to $Z$.
`kpLevel_traceClass_of_residual` applies the preceding decomposition
and the level averaging identity. In particular,
`kpRankTwoFixedLevelTraceClass_of_residual` deduces the rank-two
fixed-level assertion assuming trace class for these residual tensors.
No classification of residual representations is assumed in the splitting
argument.
