# A common denominator for dual Gram charts

The chart `dualGramChart` in `HermitianDualGram` uses the inverses of
the diagonal Gram coefficients. For a positive integer $N$,
`divideGramEntry` sends a unit $x$ to the unit with value $x/N$ and inverse
$N x^{-1}$. The scalar action is through the rational algebra structure.
If the involution fixes $x$, it fixes the new inverse by linearity and the
involution identity for units.

For a diagonal Gram matrix $H$, `diagonalGramUnit_divide` identifies the
entrywise construction with $H/N$ by checking diagonal and off-diagonal
entries separately. `matrixAdjoint_divide` proves that the hermitian and
adjoint identities are preserved by this scaling, using linearity of
`matrixStar` and bilinearity of multiplication. Likewise
`diagonalGramUnit_divide_mul` takes $HZ=H'$ to $(H/N)Z=H'/N$.

Suppose a subring spans the division algebra over the rationals. For a
finite common block with unit coefficients $c_j$ and two symmetric units
$x,y$, `exists_integralDualScale` applies `exists_nsmul_mem_order` from
`HermitianScaledOrder` to the family
$$
  x^{-1}/2,\qquad y^{-1}/2,\qquad c_j^{-1}.
$$
The product of the resulting positive integers is a common denominator,
since the subring is closed under integer multiples. In particular all
$N c_j^{-1}$ belong to the subring. Taking rational levels $-N x^{-1}$
and $-N y^{-1}$ gives integral plane parameters by `planeParameter` from
`HermitianPlaneUnfolding`. Their sums with their involution images are
$N x^{-1}$ and $N y^{-1}$ by `planeParameter_level`.
