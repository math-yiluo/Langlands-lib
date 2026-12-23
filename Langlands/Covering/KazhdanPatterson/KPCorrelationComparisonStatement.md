# Comparing Hecke words on single correlations

`KPCorrelationComparisonStatement` is an internal sufficient condition for `KPInvariantSpectralExpansionStatement`. It tests the mixed comparison only on kernels $s^*\ast s$ on the covering side at infinity. It asks for a trace prescription at one ordinary cuspidal index at a time.

## Hypothesis

Use a number field $K$ with compact additive adelic quotient, positive cover degree $n$ with a primitive root in $K$, rank $r+1$ with $r>0$, cocycle parameter $c$ satisfying `KPMezoAssumptionOne`, trace cover data, and continuous identifications of the finite completions with continuous inverses agreeing on $K$. Fix a nonzero right invariant finite measure on the automorphic quotient. For every sufficiently large finite set $V$ take the following data.

* Outside $V$ use tame places with a choice of uniformizers. At each place of $V$ take splitting data inducing the required topology and a Haar measure.
* Take a pairwise orthogonal family $B$ of irreducible subrepresentations spanning the discrete part after closure.

There must be real labels $d$ on ordinary cuspidal indices and $\delta$ on the quotient Hilbert submodules, with `TraceCentralLabels` on $B$. For every real $t$, anti-genuine finite test tuple and ordinary orbital match with measure ratios $a$, the following two conditions hold.

1. For each smooth compact kernel $s$ at infinity there is an ordinary kernel $k$ giving `KPMixedBlockIdentity` with scale `kpOrbitalWordScale` for $a$. The ordinary word trace uses $k$, the matched finite tests and $d=t$. The genuine word trace uses the tame word operator composed with `traceTest` for $s^*\ast s$ and $\delta=t$.
2. For each spherical cuspidal family index $i$ with $d(i)=t$ there is a normalized finite complex combination $\varphi$ of irreducible unitary traces at infinity. For every $s$ one can choose $k$ as above with infinite operator trace at $i$ equal to $\varphi(s^*\ast s)$. The combination can depend on $i$ and the finite data. The first condition still applies when there are no such indices.

## Reduction

`KPCorrelationComparisonStatement.comparison` chooses compatible splittings, Haar measures and orbital matches by `kpLinearOrbitalWeight`. On each correlation both principal word functions have atomic expansions, so `KPMixedBlockIdentity.discrete` removes the diffuse contributions. The two kernel maps of `KPWordKernelMaps` are linear. Thus `KPGenuineBlockIdentity.of_correlations` extends existence of matching tests modulo proper blocks to arbitrary kernels, giving `KPGenuineBlockComparison` in all required ranks.

For `KPCorrelationComparisonStatement.approximate`, fix $i$. Use `exists_traceWeightFamily` to realize the infinite trace factors on its whole lift fibre. When $d(i)=t$, use the prescribed $\varphi$. Otherwise `kpLinearInfiniteOperator_normalized` gives an auxiliary normalized trace by the irreducible integrated representation of $i$, and only condition 1 is needed for matching. Apply `KPNormalizedArchTrace.approximate` to approximate one simultaneously on the fibre and at the extra coordinate. The fibre coordinates have nonnegative real part. Each resulting correlation admits a matching ordinary test, which proves `KPApproximateTransferredComparisonStatement`.

`kpInvariantSpectralExpansion_of_correlationComparison` now follows from `kpInvariantSpectralExpansion_of_approximateTransferredComparison`. This implication leaves the mixed comparison and the single-index prescription as hypotheses.
