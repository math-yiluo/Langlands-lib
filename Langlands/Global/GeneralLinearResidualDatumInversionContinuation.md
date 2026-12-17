# Simultaneous continuation from inversion products

For a contour $C$ and its source labels $L$, `HasInitialInversionProducts`
requires that for every index $i$ there is a function in
`inversionProductSpan L (C.weylSlot hc i)` which agrees with
`initialPlaneCoefficient` on all singleton planes with sufficiently large
ordered real gaps. The threshold can depend on $i$. The coordinates of the
initial plane have real parts given by its centre, and the identity applies
to every imaginary parameter on that plane.

`IsInversionContinuation` asks for functions $g_i$ and $R_i$ satisfying
`IsInversionNumerator`, with the $g_i$ agreeing with all the initial
coefficients as above for a single threshold. It only requires holomorphy
of the numerators on a neighborhood of the weakly ordered chamber.

`HasInitialInversionProducts.continue` derives such a continuation from
the product hypothesis. Apply `admitsGapClearing_of_mem_inversionProductSpan`
to each function. The intersection of the analyticity loci of the numerators
is open by finiteness. Finite upper bounds for the constants and degrees give
a common polynomial estimate on each part with bounded real coordinates.
Let $P_i$ be the product of $s_j-s_k-1$ over the equal-label inversions
of the permutation. Set $g_i=R_i/P_i$ using total division in Lean.
The clearing identity is required only where $P_i$ is nonzero. In particular
this holds when all ordered gaps exceed $1$. Taking a common upper bound
also for the thresholds of the initial identities gives the result.
