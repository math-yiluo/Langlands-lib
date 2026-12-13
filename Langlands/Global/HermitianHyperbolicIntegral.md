# Dilation of a real Hermitian fiber integral

This calculation implements the local scaling argument of A. Weil, *Sur la formule de Siegel dans la théorie des groupes classiques* (1965), p. 74, (40), for tests on the explicit chart `hyperbolicLast`.

`hyperbolicChartIntegral` integrates a test at $z=\operatorname{hyperbolicLast}(i,x,y,j(w))$ against multiplicative left invariant measure in $y$ and additive Haar measures in $w$ and $x$. In the intended chart, $j$ parametrizes the skew elements. The integral is defined directly in these coordinates. Its comparison with a global orbital measure is a separate matter.

Suppose $q(tx)=t^2 q(x)$ and $t>0$. By `hyperbolicLast_smul` the dilated test at level $i$ is evaluated at level $t^2 i$ on $(tx,ty,t^2w)$. Central multiplication of the unit coordinate preserves its measure. The two additive Haar substitutions give the factor $t^{-\dim E-2\dim W}$. Write $\dim E=2n$ and $\dim W=d$. Weighting the test by $t^{n+2d}$ leaves the factor $t^{-n}$. This weight is the square root of the ambient dilation modulus when the real algebra has dimension $2d$.

`hyperbolicChartIntegral_test` treats tests of the form $\kappa(\text{level}) f(x,y,\text{skew})$. The integral at $t^2i$ equals $\kappa(t^2i)$ times the fixed integral of $f$. When $\kappa$ is continuous at zero and both limiting factors are nonzero, `mass_eq_of_hyperbolicChartIntegral` applies `mass_eq_of_dilations` for $n>0$. It assumes an absolutely summable character expansion with a uniform bound, and a coefficient equal to the difference of two real masses times the weighted chart integral. The proof gives equality of the masses under those assumptions.
