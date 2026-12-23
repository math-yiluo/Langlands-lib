# Real correction coefficients at spectral zero in every Levi

`RealLeviCorrectionStatement` concerns the coefficients multiplying the
perturbed integrals in Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, II.1.2(2) (p. 186) and II.1.5(1)
(pp. 194–196). It also applies the comparison of II.1.5 to the chamber
sum at spectral zero inside each Levi.

Use an ambient root set \(R\) and a Levi flat \(a\). Assume that the
coroot of each geometric rank-one test lies on the line of its root.
Assume the partitions by positive multiples of indivisible roots on the
geometric, real, and twisted restricted root sets as in
`RealCorrectionComparisonStatement`. Write \(T\) for the nonzero
restricted roots in \(a\) and \(I\) for the indivisible members of \(T\).

For each \(L\) in `leviSpaces R a`, take \(U\) to be the roots in
\(R\) vanishing on \(L\). Each of the original and modified vector
systems, and their difference \(d\), defines a family on \(U\) for
any real base function \(b\) with Lean's real logarithm convention.
The chamber sum `cM` has a limit at spectral zero through
`weightRegular U a`. This approach filter is nontrivial, and the limit
is `leviCorrection R a L` for the corresponding family.

Consider the family for \(d\) with base `expRootBase H`. At regular
heights \(H\), its Levi coefficient agrees with that obtained using
`residualBase I H`. The latter coefficient is smooth for all heights.
Consequently the comparison coefficient has a limit as regular heights
tend to zero, given by the residual coefficient at zero.

This concerns the weighted chamber sum on \(U\). The separate face
operation `comparisonPrime` in the descent formula involves different
denominators.
