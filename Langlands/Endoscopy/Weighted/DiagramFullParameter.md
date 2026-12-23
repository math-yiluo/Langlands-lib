# Dual parameter after both enlargements

The parameter used with the [full geometric point](DiagramFullPoint.md)
in the comparison of Mœglin–Waldspurger I.6.3(13) has point component
$((s,1),1)$, where $s$ denotes the original point component. The first
cochain coordinate starts with the original cochain divided by the
[positive root product](DiagramDualCoordinates.md) on the support.
`fullParameter` multiplies this by `dualCorrection`. The cochain on
unordered pairs in the support is unchanged, and `dualAux` supplies
the coordinate outside the support.

Write $x$ for the dual norm on the original copy and $n$ for the coroot
multiplicity. On the original copy the [dual lift](DiagramDualEvaluation.md)
is $1$. On the second copy of an asymmetric row it is $x^n$ and the two
inversions of the cocharacter cancel. Thus `dual_inversion` expresses
the correction as the product of the original cocharacters applied to
$x^n$ for inverted representatives on the second copy. The cycle equation
fixes the character values under transport of the point. `dual_right`
therefore gives $x^n$ on inversions of the original copy, $x^{-n}$ on
inversions of the second copy and $1$ elsewhere.

Both additional terms depend only on the locally constant inversion set,
so they are continuous for a continuous map from the Weil group. Assuming
regularity of the original dual complex means continuity, this proves
regularity for the second lift using the first reduction. Here the
original dual representative is a cycle and $n$ is odd on the support.
`dualLift_eq` computes the lifted representative by the formula for a
signed point lift. Its cycle property gives `fullParameter_cycle`.
