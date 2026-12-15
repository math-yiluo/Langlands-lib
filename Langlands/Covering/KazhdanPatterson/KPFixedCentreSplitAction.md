# Action of a normalized split average

Write $e:G\simeq P\times M$ for a topological group isomorphism and
$\alpha,\mu$ for Haar measures on the two factors. To use coordinates
$\beta:D\to G$ with Haar measure $\delta$, take a Haar measure $\eta$ on
$G$ whose restriction to the range equals $\beta_*\delta$.
`exists_kpOpenRangeHaar` supplies such a measure for a continuous open
homomorphism with finite kernel. Indeed the map onto its range is proper by
`Global.isProperMap_groupHom_of_finiteKernel`. The Haar restriction argument
from `KPCoefficientScalarMeasure` then applies.

Let $k$ be continuous with compact support and vanish outside this range.
Suppose the compact representative of a central test $t$ equals the split
average of $c^{-1}k$. For a continuous Hilbert space valued function $F$ on
$M$ transforming on the left by the central character of $t$,
`KPTraceCentralTest.integral_normalizedSplit` gives
$$
\int_M t.\mathrm{cut}(m)F(m)\,d\mu(m)
= a\int_D k(\beta x) F(e(\beta x)_2)\,d\delta(x).
$$
Here `kpSplitActionScale` defines $a$ as the product of the diagonal cutoff
scalar, the Haar ratio of $(e^{-1})_*(\alpha\times\mu)$ to $\eta$, and
$c^{-1}$. The proof uses `integral_cut_smul`, `kpTraceSplitAverage_integral`
and the pushforward integration formula on the range.

For discrete intersection of the rational subgroup with the centre, the
cutoff scalar is the volume of the central quotient. Hence the scale is
independent of the choice of test with fixed central measure and fixed
remaining parameters. It is nonzero for a central Haar measure and
$c\ne 0$. The formula applies to orbit maps in the specified character
space and leaves the construction of the open subgroup coordinates separate.
