# Weyl weights on compact open branches of the power map

`KPRegularPowerWeightsStatement` concerns a regular semisimple matrix $y$ in
$\mathrm{GL}_r(F)$ over a characteristic-zero nonarchimedean local field, an
exponent $n$ nonzero in $F$, and a bi-invariant Haar measure $\mu$. The roots
$t^n=y$ form a finite set. Prescribe a neighborhood of each root. There is a
neighborhood of $y$ such that the inverse image of each compact open subset
$B$ of it is a disjoint union of compact opens $D_t$ in the prescribed
neighborhoods. Writing $\Delta$ for `kpWeylDiscriminantFactor`, one has

$$
\Delta(y)|n|_F^r \mu(D_t)\frac{\Delta(y)}{\Delta(t)}
=\mu(B)\Delta(t).
$$

This is the local volume identity needed to integrate the Weyl quotient in
`kpStarPullback`. The equality uses the residue-normalized absolute value and
is cast into the complex numbers for character calculations.

`kpRegularPowerWeights` derives the formula from `kpRegularPowerBranches` and
`kpRegularPowerJacobian`. Shrink the common neighborhood to the regular locus.
The full inverse image of $B$ is compact by `kpRegularPowerCompactness`.
Removing the union of the other open branches gives each compact piece. The
restricted pushforward gives its volume as $\mu(B)$ divided by the absolute
value of the determinant of `kpPowerLinearTerm n t`. Taking absolute values
in the Jacobian identity and writing each absolute discriminant as the square
of its Weyl factor gives the displayed formula.
