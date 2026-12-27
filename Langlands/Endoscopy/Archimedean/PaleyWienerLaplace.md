# Paley–Wiener estimates from Euclidean support

Let $f$ be a smooth complex-valued function on $\mathbb R^n$ supported in the closed ball of radius $r>0$ about zero. Use the negative phase convention of `Langlands.Analysis.compactHeightLaplace` and the standard Euclidean measure. Then `PaleyWienerLaplaceStatement` asserts that
$$
F(z)=\int_{\mathbb R^n}\exp\big(-\textstyle\sum_j z_j x_j\big) f(x)\,dx
$$
is entire and satisfies, for every natural number $N$, a bound
$$
(1+\|z\|)^N\exp(-r\|\operatorname{Re}z\|)\,|F(z)|\le C_N
$$
throughout the complex dual. In every dimension and for each such radius one can choose $f$ with $F(0)=1$.

The estimate is the scalar condition (2) of Mœglin–Waldspurger, vol. 1, IV.1.3, p. 430. It relates the definition of a scalar Paley–Wiener space by Euclidean Fourier transforms, used by Delorme–Mezo, §6, p. 361, to that condition. The normalized transform can provide decay in directions transverse to a parameter subspace in an extension argument. Only the forward transform estimate and existence of a normalized example are asserted here.
