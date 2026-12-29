# Quantitative Jordan Riemann sums

Write $d=[F:\mathbb Q]$ and normalize additive Haar measure to give the
principal adèles covolume one. For a continuous compactly supported complex
test $f$ satisfying `JordanTranslationBound`, `eventually_jordanTheta_error`
proves that there is a constant $C\ge0$ such that

$$
\left| |t|\sum_{a\in F^\times} f(ta)-\int f(y)\,dy\right|
\le C |t|^{1/d}
$$

for all sufficiently small idèle norms. `jordanRootNorm` denotes the last
factor. The same estimate holds when the sum includes zero.

The proof refines the argument of `KPRankTwoJordanRiemannSum`.
A continuous compactly supported nonnegative majorant equals one on the
support of $f$ and its translates by a compact neighborhood of zero.
`eventually_bounded_adele_representatives` chooses a small representative
in each scaled additive coset, uniformly bounded at infinity by $B|t|^{1/d}$.
The translation bound thus controls the difference between the lattice sum
at zero and at each shift by $LB|t|^{1/d}$ times the shifted lattice sum
of the majorant. Integrating in the shift and using `jordanLatticeSum_average`
gives the first estimate. Removing zero costs $|t|\,|f(0)|$, absorbed since
$|t|\le |t|^{1/d}$ for $|t|\le 1$.
