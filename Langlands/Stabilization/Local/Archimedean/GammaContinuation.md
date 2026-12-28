# Continuing the elliptic spectral identity

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, IX.7.3, pp. 1105–1106, pass from Fourier transforms on
$i\mathcal A_{\tilde M}^*$ to (3) and then to the finite polar set in (4).
`GammaContinuationStatement` isolates the analytic continuation in this
argument. In the intended application $F$ is the compact spectral evaluation
minus the compact rational one and the expression on the right is the
elliptic expansion of the pairing with $\sigma$ on an unstable test.

Let $V$ be a complex normed space. `AxisLines axis` means every $z\in V$
has the form $x+i y$ with $x+t y$ in the image of `axis` for all real $t$.
The imaginary form of a complexified real vector space has this property.
Assume $F$ holomorphic off the finite family $H$ of equations $h(z)+d=0$,
the $e_j$ entire, and the following equality on the image of `axis`.
\[
 F(z)=\sum_{j\in s} e_j(z)\sum_{b\in B_j} c_{jb}
                \prod_{(a,d)\in b}\Gamma_1(a(z)+d).
\]
Here the finite products use `gammaOneReg`, with value $\log 2$ at zero,
as in `GammaOneStatement`. That statement supplies the holomorphy of this
normalization away from the nonzero integers. No condition on the
orientation of $a$ is needed for continuation.

The conclusion is the displayed equality at every point outside $H$ where
all arguments of the displayed factors avoid the nonzero integers. In
particular the sum there agrees with the holomorphic representative $F$
even near possible poles of its separate terms outside $H$. The equality
on the axis and the analytic bounds on $F$ and $e_j$ are inputs.
