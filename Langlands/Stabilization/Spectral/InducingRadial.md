# The radial equation in the discrete inducing space

`Langlands.Stabilization.Spectral.InducingRadialStatement` lifts the scalar section equation of `CorootRadial` to a Hilbert space. It applies on a layer where all constant terms strictly below the chosen parabolic vanish.

Fix induction data $D$, a standard family and an index $Q$. Assume that the compact subgroup $K$ is Iwasawa for the minimal parabolic and for $Q$, and that its pullback to each Levi is maximal compact. Let $X$ and a basis $(v_j)$ in the relative coroot coordinate space $B$ satisfy `CorootHeightEquation` for $Q$. Let $f$ represent an eigenrow of level $U$ and real eigenvalue $s$ in the sense of `RepresentsEigenrow`. Assume $f_I=0$ at every index $I<Q$ in this family.

Write $Y$ for `InducingParabolic.ofStandard` at $Q$ and $u_b$ for the normalized height section of $f_Q$ at the character height of $b\in B$. There is a family $a:B\to Y.\mathrm{Space}$ in the completed discrete inducing space at parameter zero with the following properties.

* $u_b$ is a normalized continuous section for $a(b)$, in the sense of `Y.IsSection`.
* Along every real line $p(t)=b+tw$, the curve $a\circ p$ is twice continuously differentiable in Hilbert norm. For $k=1,2$ its $k$th derivative at each $t$ is represented by the function $g\mapsto (d/dt)^k u_{p(t)}(g)$. Here `Y.Represents` means equality almost everywhere of the Iwasawa restrictions with the corresponding $L^2$ classes.
* For every right action $\rho$ satisfying `Y.IsRightAction`, every $a(b)$ is fixed by finite elements in $U$ whose adelic images belong to $K$. The elliptic image for $\rho$ and the norm-one projection of $X$ is

$$
s\,a(b)+\sum_j\left.\frac{d^2}{dt^2}a(b+tv_j)\right|_{t=0}.
$$

The last assertion uses `HasEllipticImage`. Against every test vector the archimedean orbit coefficient is smooth and its elliptic value equals the inner product of this image with the test vector.

This is a derived consequence of the cuspidal height section criterion in `CuspidalHeightSection`, finite interpolation on lines, and the identification of elliptic images of inducing forms in `InducedRadialForms`. The hypothesis on smaller constant terms permits using the inducing space before any relative truncation.
