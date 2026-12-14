# Geometric orbital transfer for even covers of GL₂

`kpRankTwoOrbitalTransfer` proves [the orbital transfer theorem](KPRankTwoOrbitalTransfer.md).
For each Schwartz–Bruhat test on the cover, a single Schwartz–Bruhat test on
the linear group matches its anti-genuine average at every $x$ with $x^n$
regular semisimple, for every regular right-invariant measure on the
centralizer quotient. The construction uses no representation.

The proof applies [`kpRankTwoOrbitalPatching`](KPRankTwoOrbitalPatching.md)
to three local existence theorems. Write $a=\operatorname{tr}(x)/2$,
$d=a^2-\det x$, and let $B$ be the upper right entry of
$\begin{pmatrix}a&1\\d&a\end{pmatrix}^n$. The local theorems give tests on
neighborhoods of all parameter pairs with $a^2-d\ne 0$.

* [`kpRankTwoAffineTransfer`](KPRankTwoAffineTransferProof.md) handles $B\ne 0$,
  including $d=0$ where $B=na^{n-1}$.
* When $B=0$, the nonzero parameter $d$ is either a square, covered by
  [`kpRankTwoSplitTransfer`](KPRankTwoSplitTransferProof.md), or a nonsquare,
  covered by [`kpRankTwoNonsplitTransfer`](KPRankTwoNonsplitTransferProof.md).
  These neighborhoods control regular powers even when the power at the
  center is scalar.

The patching theorem bounds the relevant pairs by a compact set using the
projection of the support of the covering test. It glues the local tests by
clopen cutoffs in the invariant parameters, starting from the zero test.
Each conjugacy orbit lies in one fiber of $(a,d)$, so each cutoff selects
the same test along the entire orbit. This preserves the orbital identity
simultaneously for all the measures in `KPRankTwoMatching`.
