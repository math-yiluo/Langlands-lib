# Trace summability at a fixed finite level

`IsKPRapidAtLevel m π hπ τ U` requires that every smooth compactly supported
archimedean kernel integrated against the family $π_x$ and composed on the
right with the projection $P_x$ onto $τ_x(U)$-fixed vectors belong to
`kpRapidHilbertSchmidt`. This includes operator norm continuity in the
spectral parameter and rapid decay in Hilbert–Schmidt norm.

`KPTraceSummable.of_finite_level` deduces absolute summability of integrals
of traces for orthogonal compressions of the combined test operator with
block multipliers. The blocks are complete, separable and pairwise
orthogonal. The multipliers are weakly measurable on each block, bounded
almost everywhere by a common nonnegative function integrable after
multiplication by one inverse power of $1+\|x\|$. The finite action is
isometric, measurable on vectors both in the finite variable for each
parameter and jointly almost everywhere, and commutes on $U$ with the
archimedean action. The finite test is integrable for a left invariant
s-finite measure and invariant by left translation under $U$.

The argument derives this criterion from `kpSmoothedKernel.rapid_of_fixed`
with both factors equal to $P_x$. Commutation follows by using the inverse
archimedean action as the adjoint. The finite integrated operator $Q_x$
has range fixed by $U$ by `integratedIsometricAction_leftFixed`, so
inserting $P_x$ immediately before $Q_x$ in the product leaves it unchanged.
The norm of $Q_x$ is bounded by the finite test's $L^1$ norm, and parameter
measurability follows by integration.

`KPTraceSummable.of_rapid_right` handles this last factor for any rapidly
decaying trace family $S_x$. Cyclicity writes the pairing
$\operatorname{tr}(A S_x Q_x)$ as $\operatorname{tr}(Q_x A S_x)$, so the
uniform norm bound for $Q_x$ only multiplies the rapid bound by a constant.
Evaluation of continuous linear maps is continuous, giving vector
measurability of $S_x Q_x$. `KPTraceField.traceSummable` then applies. The
criterion leaves the Hilbert–Schmidt estimate for $P_x$ as a hypothesis.
