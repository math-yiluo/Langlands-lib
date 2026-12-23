# Two restrictions in the comparison of real correction factors

`RealCorrectionComparisonStatement` concerns the rank-one coefficients
of `RealCorrection`. It combines the passage to real roots in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.3(1) (p. 189) and II.1.4(1) (p. 192), with the comparison
of the two correction products in II.1.5 (pp. 194–196).

Assume that each of the following three finite root sets is partitioned
by the positive integral multiples of its indivisible members.

* The geometric roots in the neutral semisimple centralizer
* Their nonzero restrictions to the real split center of the Levi centralizer
* The nonzero ambient roots restricted to the twisted Levi split component

Here the first set is `C.roots`, the second is `C.realRoots`, and the
third is \(T=(\operatorname{restrictedRoots}(a,R))\setminus\{0\}\).
The third set may also contain roots outside the image of the second.

On each block of the second partition the sum of the modified vectors
equals Arthur's vector at the indivisible root. After projection to the
twisted Levi and transport by the specified isometry, the difference
\(d=C.\mathrm{modified}-C.\mathrm{original}\) therefore sums to zero
on each block of the third partition.

Write \(c(H)\) for the product with coefficient \(d\) and base
\(\left|e^{\langle\alpha,H\rangle}-e^{-\langle\alpha,H\rangle}\right|\).
For all \(H\), the modified family equals the pointwise product of
\(c(H)\) and Arthur's family, using Lean's value of the logarithm at
zero. For regular \(H\) and every chamber, \(c(H)\) agrees with the
family \(r(H)\) using `residualBase` from `RootComparison`. This family
is jointly smooth in \(H\) and the spectral parameter. The regular
approach to zero is nontrivial and for each fixed spectral parameter
\(\Lambda\), `dPrime` of \(c(H)\) tends to `dPrime` of \(r(0)\).
The assertion concerns this height limit with \(\Lambda\) fixed.
