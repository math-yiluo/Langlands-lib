# The finite-place Euler product in the adelic block-swap integral

For two cuspidal spectral presentations \(D,D'\) and a finite set \(S\)
containing both exceptional sets, `partialBlockSwapScalar` is the partial
Rankin–Selberg ratio \(L^S(s,D\times D')/L^S(s+1,D\times D')\).
In the block-swap normalization of Mœglin and Waldspurger, \(D'\)
represents the contragredient of the second block, and \(s\) is the
difference of the two inducing exponents. The ratio is the contribution
of the unramified places with unit epsilon factors to the scalar in
*Le spectre résiduel de GL(n)*, §I.1, p. 607 and §II.1, pp. 643–644.

`exists_partialEulerProduct_ne_zero` gives a right half-plane on which
the partial Euler product is nonzero. The Satake bounds make each
polynomial factor \(1-\alpha\beta q_v^{-s}\) nonzero sufficiently far to
the right, and the sum of the absolute deviations of the local factors
from one is finite there.

`hasProd_partialBlockSwapScalar` uses this nonvanishing at \(s+1\)
and takes the quotient of the two convergent products. The result is
convergence of the product of local ratios on a right half-plane.

`intertwiningIntegral_blockSwap_eq_partialBlockSwapScalar_mul` uses the
matrix integrand of the block swap with the covolume-one measure.
It assumes integrability, a scalar translation law at each \(v\notin S\)
for the integrand at matrices integral at \(v\), and the sum of those
scalars over the local additive quotient
\(M_{t+1,r+1}(F_v)/M_{t+1,r+1}(\mathcal O_v)\). That sum is prescribed to be
the local pair ratio at the supplied parameter \(s\). The translation law
and sum give the factor for enlarging any finite set of places by \(v\).
Exhaustion by these enlargements identifies the full integral with the
partial ratio times the integral over the matrices integral outside \(S\).
