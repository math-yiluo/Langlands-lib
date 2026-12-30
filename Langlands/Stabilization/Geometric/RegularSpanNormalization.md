# Comparing regular normalizations by a finite span

The Levi orbital comparisons of Arthur, *A stable trace formula III.
Proof of the main theorems*, §3, pp. 39–41, (3.10)–(3.12′), involve a
specified basis and choices of measures. Here the basis $B$ is on the
actual Hecke space of the central height domain for a finite set of places
containing the infinite places. `regularSumSpan` is the algebraic span of
all its basis-normalized regular stable sums.

## Criterion

Fix a complete Haar family $P$ with centrally invariant images. Choose
reference offsets $u_\delta$ and desired offsets $z_\delta$ in the central
torus. Form the sums $S_\delta$ of the ordinary measured integrals at
`liftsAt` for the reference offsets. Their common kernel is `measuredKernel`.
`HaarFamily.normalization_iff_span` says that a regular normalization of
$B$ compatible with $P$ at the desired offsets exists if and only if all
three conditions hold.

1. Every ordinary basis label occurring in a regular stable class has an
   orbital integral realization up to a nonzero scalar.
2. The prescribed stably null space is the common kernel of the $S_\delta$.
3. Each $S_\delta$ belongs to `regularSumSpan`.

The third condition allows a finite linear combination involving any
regular stable classes. The kernel condition is imposed separately.

## Proof

`regularStableSum_weighted` uses the unique ordinary orbital ratios at the
chosen lifts to express the basis sums by inverse weights on the measured
integrals. Consequently `regularStableSum_independent` follows from
independence of the measured weighted sums. Only the first condition is
needed for this independence.

By `weighted_mem_span_iff`, membership of $S_\delta$ in the indicated span
means the ordinary ratios are all equal within its class. Conversely a
common ratio expresses $S_\delta$ as one multiple of the corresponding
basis sum. `regularKernelAt_iff_mem` identifies this comparison with the
kernel test at the same class. Transfer of that test between normalized
lifts gives `matchesBasis_iff_span`. Then `measuredKernel_eq` cancels the
nonzero class scalars to identify the two common kernels. Applying the
central translation criterion `HaarFamily.normalization_iff` finishes both
directions for arbitrary desired offsets.
