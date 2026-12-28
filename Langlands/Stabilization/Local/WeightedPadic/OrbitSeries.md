# Fourier expansion along an inducing orbit

`OrbitSeriesStatement` gives the series used for Paley–Wiener localization
in Waldspurger, *La formule des traces locale tordue*, arXiv:1205.1100v2,
§6.4 (6)–(8), pp. 133–135. Its inputs are a rational inducing orbit with
source `U`, compatible `DescentGeometry` between the three spaces, a
weighted family and a linear extension $w$ of that family to the virtual
trace space. The Levi height lattice is full and the ambient and Levi
characters are admissible. The inducing lattice and character satisfy
these conditions by the orbit and its source.

Write $\Gamma$ for the lattice of the inducing Levi $\tilde N$, $q$ for
its linear projection to the lattice of $\tilde M$, and $u(\nu)$ for the
orbit in the trace span. Fix a compact smooth ambient test $f$. The
first assertion gives an `InducedOrbit.DescentSeries` for $x\mapsto w(x)(f)$.
The remaining assertions specify the expansion with the actual face data
$H$ of `RationalDescent` and any probability Haar measure $\sigma$ on the
imaginary torus of $\Gamma$.

For a Levi flat $Z$, with corresponding group $\tilde Y_Z$, put
$$
 K_Z(\nu)=\chi_{y_0}(\nu)\sum_i c_i
 J_{\tilde N}^{\tilde Y_Z}((\tau_i)_\nu,f_{\tilde P_Z}),\qquad
 a_Z(y)=\int K_Z(\nu)\chi_{-y}(\nu)\,d\sigma(\nu).
$$
Here $c_i,\tau_i,y_0$ are the coefficients, inducing representations
and origin correction of `OrbitSource`. The function `OrbitSource.term`
is $K_Z$. It is smooth, and its Fourier coefficients are rapidly
decreasing and absolutely summable. With the determinants $d_Z$ of
§5.3 (7), the statement gives for every $\nu$
$$
 w(u(\nu))(f)=\sum_Z d_Z K_Z(\nu)
   =\sum_Z d_Z\sum_{y\in\Gamma} a_Z(y)\chi_y(\nu).
$$
The first identity comes from §5.4 (iv) by linearity, including the
monomial of the inducing orbit on both sides. Smoothness and Fourier
inversion on the face families explain the second identity.

For $d_Z\ne0$, write $q'_Z$ for `OrbitSource.other`, the projection to
the original height image of $\tilde Y_Z$ by the linear part of the
Levi height. Then $q'_Z(\operatorname{supp} a_Z)$ is finite and
$y\mapsto(q(y),q'_Z(y))$ is injective. Indeed, for each summand before
the monomial, the cutoff identity confines its affine projection to the
heights meeting the compact support of the constant term. Passing to the
linear projection subtracts the fixed origin and multiplying by the
monomial translates the coefficients by $y_0$. A finite union of these
translated projections is finite. In the common realization on $a$, the
kernel of $q$ lies in $b^\perp$ by orthogonal projection and the kernel
of $q'_Z$ lies in $Z^\perp$ by the relative-space condition for the
face. The nonzero determinant makes their intersection zero. These are
the projection conditions of the argument in §6.4 (8).
