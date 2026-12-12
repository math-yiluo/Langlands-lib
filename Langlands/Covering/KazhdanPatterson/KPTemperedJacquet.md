# Weak Jacquet inequalities for covered general linear groups

`kpTemperedJacquet_norm_le_one` specializes the coefficient estimate of
`KPTemperedRay` to the normalized genuine Jacquet module of a tempered
representation of a positive-rank cover. The point is central in the covered
Levi and projects to a block scalar with nondecreasing valuations in the
multiplicative ordering. Every eigenvalue there has absolute value at most one.
This is the necessary inequality used in the refinement argument for Zou,
Lemma 3.19.

The proof projects two opposite-unipotent, Levi, unipotent factorizations to
the linear group and uses injectivity of the block product there. The outer
factors lift uniquely through the chosen radical sections. Cancellation then
recovers the middle factor. For strict contraction we lift descending powers
of a uniformizer and raise the result to the cover degree. The construction in
`CoverIwahoriTransport` supplies small compact open subgroups for both this
strict point and the given weak point. The normalized Jacquet equivalence
transfers the eigenvector to the twisted coinvariants used in the estimate.

`kpTemperedJacquet_prefix_norm_le_one` takes the degree power of the lifted
scalar uniformizer on an initial segment of the blocks. Monotonicity follows
from the uniformizer's valuation being strictly less than one.
