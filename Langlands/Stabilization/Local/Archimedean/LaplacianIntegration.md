# Repeated integration by parts on the regular open set

This is the local calculus in Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 2, IX.8.7 (7), printed p. 1133. It applies with
$s=\mathfrak u_{\rm reg}$ and $t=m(r-j)$. Use orthonormal coordinates and an
additive Haar measure on the coordinate space. `FiniteOrderTest s k f` means
$f\in C^k(\mathbb R^n,\mathbb C)$ with compact support contained in $s$.

`LaplacianIntegrationStatement` first states the composition law
$\partial_{PQ}g=\partial_Q(\partial_Pg)$ on any open $s$ for $g$ smooth
there. As in `SingularDerivativeBound`, the operators use ordered iterates of
coordinate partial derivatives. Outside $s$ the values of $g$ are arbitrary.

Put $L=\sum_i X_i^2$ and let `torusLaplacian` be $\Delta=\sum_i\partial_i^2$.
For a test $f$ of order $k+2t$, the $t$-fold iterate $\Delta^t f$ is a test
of order $k$ whose support is contained in the support of $f$. For any such $g$
all products $f\,\partial_Pg$ are integrable, and
$$
\int f\,\partial_{L^t}g=\int (\Delta^t f)g.
$$
Both integrals are bilinear. This separates the regularity needed for the
localized fundamental solution from smoothness of the orbital integral.
