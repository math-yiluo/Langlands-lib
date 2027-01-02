# Cartan truncation of smooth weighted coefficient integrals

`OrbitCoefficientAsymptotics` is a form of the polynomial-exponential
estimate for a smooth spectral weight. The weight is independent of any
choice of tests, bases or section coordinates. This module states the
estimate and defines the integral to which it applies.

## Integral and truncation

Fix a characteristic-zero nonarchimedean local field, a source space
$X$ with admissible character, a compatible orbit measure $m$ for its
fixed center, and any `OrbitCartan X`. For ordinary Fourier data $s$
and one of its semistandard components $t$, take any two vectors $u,w$
in the product compact picture. The amplitude $B$ is any complex function
on `OrbitBasis.Parameter X s t` smooth in the real exponential coordinates
of the finite torus. With $g$ the chosen representative of the class $q$,
`orbitWeightedCoefficient` is
$$
 J(q)=\int B(z)\,\omega(g)\,
 \overline{m_t(z)\langle R_z(\alpha(g),g) E_z^{-1}u,E_z^{-1}w\rangle_z}\,d\mu_t(z).
$$
Here $m_t$ and $\mu_t$ are `OrbitBasis.density` and `OrbitBasis.measure`.
The pairing uses the inverse formal degree and is conjugate linear in
its first argument. The maps $E_z$ to the fixed compact picture and the
induced action $R_z$ are those of `OrbitBasis.coefficient`. An overall
change of Haar scale can be included in $B$.

The spectral integral comes first. The statement requires integrability
of $J$ on every full Cartan region for the pushforward of the left
quotient measure by inversion. Write $I_k(y)$ for its integral there
at parameter $\sum_l y_l B_l/(k+1)$ in the frame basis. For each $k$
there must be a finite polynomial-exponential sum $P_k(y)$ on $\mathbb Z^d$
with unitary characters and polynomials in the integer coordinates such
that for every $x\in\mathbb Z^d$ and $r\in\mathbb N$,
$$
 n^r\big(I_k(x+nv)-P_k(x+nv)\big)\longrightarrow 0.
$$
The same sum works for all translations and all powers at that level.
There is no moving-height cutoff, finite-height conclusion or comparison
of constants at different levels.

## Origin and scope

J.-L. Waldspurger, *La formule des traces locale tordue*, arXiv:1205.1100v2
(`waldspurger-2012-formule-traces-locale-tordue`, SHA-256
`1b9968515769449494c58d418cd3ddf79bbeed48f2b8b4ff02d2de8d81abc89d`),
§1.7 pp. 13–14, §§3.1–3.4 pp. 48–52 and §§3.23–3.24 pp. 92–93.
Section 3.4 starts with an arbitrary Schwartz weight and a product of two
coefficients, after the matrix decomposition in §3.3. The corollary of
§3.24 gives rapid approximation of this integral by a function of the
class of §1.7. Restriction to a fixed rational lattice gives finitely many
unitary characters and polynomials. Along a translated regular ray the
simple root values eventually grow linearly and the parameter norm is
$O(1+n)$. For nonzero direction this puts the tail in a regular cone
with norm comparable to $n$, so a decay bound of order $r+1$ suffices.
For zero direction the regularity requirement forces the positive roots
to be empty and the truncation is constant.

The formulation adapts that argument to the fixed-center quotient and
compact model of `OrbitMatrixRealization`. The twist acts on the first
factor of the product representation. In comparing with §3.3 one must
account for the transport between induced pictures, which can depend on
the parameter. A general product vector is a finite sum of tensors via
the compact product chart. The use of arbitrary compact vectors, the
normalizations of the quotient, and the applicability to every supplied
Cartan frame are part of this internal assertion. The corollary in the
source does not state these model comparisons. For the distinguished
weights coming from two compact tests, the estimate at $r=0$ gives the
full-region limit used in `OrbitCartanExpansion` after pulling characters
back along the first projection.
