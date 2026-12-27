# Detecting stable tempered coefficients by heights

This criterion implements the last implication in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, IX.7.3,
printed p. 1107, for the target of IX.6.4, p. 1094. It uses the Fourier
pairing of IX.5.7 and IX.6.3. The target here is the **tempered**
stable subspace as stated in IX.6.4. The last display on p. 1107 writes
the elliptic subspace even though the input in that paragraph is tempered.

Let $D$ be the space of tempered distributions with the dual measure
line, $D_0$ its stable subspace, $K$ the kernel of stable projection on
the ambient test classes, and $R f=f_{\tilde M}$. For a tensor
$\sigma\in U\otimes D$, let $J_{\sigma,f}$ be `rhoPairing` evaluated
at $R f$. On $u\otimes d$ this is $t\mapsto u(t)I(d,R f)(t)$. The
multipliers have temperate growth, and $I$ takes values in Schwartz
functions. `TemperedStabilityStatement` gives the equivalence
\[
 \sigma\in\operatorname{im}(U\otimes D_0\to U\otimes D)
 \quad\Longleftrightarrow\quad
 \forall f\in K,\ \forall X,\quad
 \int_E J_{\sigma,f}(t)e^{-2\pi i\langle t,X\rangle}\,dt=0.
\]
The measure is Euclidean volume with $\lambda=2\pi i\,t^\flat$.
In the application to $\sigma_{\tilde M}^{\tilde G}(\pi)$, the right
side comes from IX.6.3 and descent of the rational row in IX.6.1.

The first hypothesis requires stable distributions to annihilate these
constant terms at every imaginary twist. `UnstableInterpolation` requires
that, on each finite set of distributions, all linear functionals annihilating
$D_0$ are realized by $d\mapsto I(d,R f)(t)$ with $f\in K$, for a dense
set of $t$ depending on the finite set. This is the tempered interpolation
input suggested by the last paragraph of IX.7.3, including separation of
independent distributions on the Levi. IX.5.6 ter, p. 1073, is stated
for unstable elliptic distributions. The tempered interpolation property
is an explicit hypothesis. Once the right side vanishes, only imaginary
parameters enter this criterion.
