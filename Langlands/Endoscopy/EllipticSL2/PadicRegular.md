# Simultaneous elliptic transfer with regular stable integrals fixed

Let \(F\) be a finite extension of \(\mathbf Q_p\), with a Haar measure on \(\mathrm{SL}_2(F)\). For a finite family of nonsquares \(d_i\) in pairwise distinct square classes, give each norm-one torus \(T_i\) a Borel Haar measure. Choose the nontrivial additive character and the pinning scalar in \(F^\times\) separately for each index.

`exists_padicTransfers_fixed_regular_iff` starts with an arbitrary Schwartz–Bruhat group test \(f_0\). A family of Schwartz–Bruhat tests \(g_i\) on \(T_i\) can be obtained from a single group test \(f\) with `SameRegularStableIntegrals` as \(f_0\) if and only if
\[
g_i(z^{-1})=g_i(z)\qquad(i\in I,\ z\in T_i).
\]

The equality constraint includes both the [geometric stable integrals on every regular elliptic quadratic model](PadicSimultaneous.md), including those outside the family, and the [ordinary orbital integrals at every regular split matrix](SplitStability.md). The latter use any compatible quotient measure for a two-sided Haar measure on its centralizer. Each regular split trace gives one rational orbit. No equality at singular orbits is part of the condition.

For one torus `AllPadicTransfers` requires the ordinary formula for \(g\), the root-cover formula for `genuineEquiv` applied to \(g\), and the auxiliary formula for its image under `auxiliaryComparison`. These hold for **every** non-norm representative and compatible family of quotient measures. The last identity ranges over auxiliary data satisfying `IsChi` and \(\mathrm{rootParameter}(\chi,x)\theta(\mathrm{hilbertMap}(x))=1\) for every \(x\). The functions in the last two formulas are determined by the ordinary target.

`allPadicTransfers_iff` uses existence of compatible regular measures to obtain \(g=\mathrm{padicTransfer}(f)\) from the ordinary identity. The three [single-torus comparisons](PadicTransfer.md) give the converse. Inversion symmetry follows immediately. For sufficiency, `padicTransfer_prescribe` produces a common \(f\) with \(f-f_0\) in the span of diagonal conjugation differences. `sameRegularStableIntegrals_of_sub_mem` combines the elliptic and split invariance theorems on this span. This derives the simultaneous assertion from the local calculation in the normalization of Kaletha, *Lectures on the Stable Trace Formula with Emphasis on SL₂*, §2.2, (2.5.1), and Example 3.37.
