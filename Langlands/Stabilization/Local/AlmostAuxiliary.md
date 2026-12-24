# Auxiliary inversion on almost compact classes

In Mœglin–Waldspurger, vol. 2, X.3.5 (1), p. 1164, the input on the left
comes from the epsilon map of VIII–IX. In the nonarchimedean setting its
values are almost compact orbital classes. The constant term on the right
is compact. This distinction matters in using inversion on p. 1165.

For a twisted source $M$ over a nonarchimedean local field of characteristic
zero, write $O$ for `Weighted.sourceChart M`. Its height takes values in the
image of the logarithm on twist-invariant rational characters. The class
$x$ in `O.almost.Q` is evaluated at $i$ using the compact slice at the
height of $i$. `almostAuxiliaryValue` is the linear form
$$
 B_p(x)=\sum_i \Delta(p,i)\,z(i)^{-1}\, I^M(i,\omega,x)
$$
on these classes. The sum uses the consistent rational representatives
for the auxiliary matching row $p$. It uses the same index of the neutral
centralizer and normalization as `auxiliaryValue` on compact classes.

`AlmostAuxiliaryStatement` gives three results derived from this formula.

* `AlmostAuxiliaryRestriction` identifies the form on embedded compact
  classes and gives a height $h$ for each row such that the compact form
  on the slice at $b$ equals $1_{b=h}B_p(x)$. An empty row gives the zero
  form. Even for two different auxiliary spaces of the same source, both
  values can be read from a common compact class. This permits using the
  compact covariance laws in a comparison of lifts.
* `AlmostAuxiliaryRecovery` concerns an identity $B_p(x)=s(p)B_p(f_M)$
  holding throughout the row space for fixed $x$ and $f$. The multiplier
  is locally constant on the open locus where the second factor is nonzero.
  The input `ExistsMatches` is solvability of the matching equations for
  this auxiliary space. The Levi constant term uses `DescentLaws`.
* `AlmostAuxiliarySeparation` asserts that two classes agree exactly when
  all their elliptic row values agree. It uses the Endoscopy inputs
  `DescentLaws` and `NonarchimedeanStatement` for the given simultaneous
  diagram, including injectivity of compact transfer. This is the
  almost compact version of the separation in `AuxiliaryDetection`.

The last two conclusions use compact transfer only. Existence of the common
multipliers in key hypothesis 1 remains a separate assertion.
