# Height decay and the mass of a partial Fourier transform

`HeightDecay.Statement` is a test function estimate for the height
variable in the absolute convergence argument of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, X.7.3,
pp. 1231–1232, proposition and (4). It uses the normalized height
coordinates of X.5.1, p. 1206. The estimate is derived from the Library's
`fourier_le_heightBound` and concerns decay in the frequency variable.
The spectral count and estimates in the infinitesimal character are
separate ingredients.

Fix a smooth adelic group, a normalized datum $B$ with Euclidean height
space $A$ and a slice $S$. For a compact test $f$ write $H_n(f)$ for
the Haar integral of `B.heightDerivative f n`. Its integrand is the norm
of the derivative of order $n$ at zero in the lifted height directions,
with the inverse central determinant included. Put

$$D_d(f)=2^d\left(H_0(f)+2^d\sum_{n=0}^d H_n(f)\right).$$

This is `HeightDecay.bound`. At every frequency $p$ the integral over
$S$ of the absolute partial Fourier transform is at most
$D_d(f)(1+\|p\|)^{-d}$.

For $d>\dim A$, suppose each $H_n(f_i)$ for $0\le n\le d$ is summable
over a sequence of compact tests. Then the bounds $D_d(f_i)$ are
summable, as are the masses at each frequency and their integrals over
frequency. The sum of these integrals is bounded by the sum of the
$D_d(f_i)$ times the integral of $(1+\|p\|)^{-d}$. The same estimate can
be applied to a sequence after a fixed kernel differential operator.
