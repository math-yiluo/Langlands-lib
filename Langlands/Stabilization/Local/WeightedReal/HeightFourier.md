# Fourier inversion in real height coordinates

`HeightInversionStatement` collects two analytic consequences of the
Fourier formulas for weighted characters. The inputs are functions on real
height spaces. In the application, $J(t)$ is the weighted character of an
imaginary twist evaluated on a fixed smooth compact test. No construction
of that character or estimate for it is assumed beyond the explicit
continuity and integrability hypotheses on the functions.

## Measures, signs and conjugation

Use origins in the affine height spaces and inner products on their
translation spaces. For a real height space $A$ the variable $t\in A$
represents $\lambda=2\pi i\langle t,\cdot\rangle$. Write
$e(s)=\exp(2\pi i s)$. The height measure is Euclidean volume and the
dual measure in the $t$ coordinate is also Euclidean volume. Thus the
measure on imaginary covectors in orthonormal coordinates has the factor
$(2\pi)^{-\dim A}$. The archimedean convention for the additional symbol
$\mathrm{mes}(i\mathcal A^*_{M,F})$ in Waldspurger §1.2 is $1$.

For integrable complex functions $J,b$ on $A$ the definitions are
$$
 C_J(X)=\int_A e(-\langle t,X\rangle)J(t)\,dt,\qquad
 \widehat b(t)=\int_A e(\langle X,t\rangle)b(X)\,dX.
$$
These are `heightCoefficient` and `heightHat`. `HeightFourierStatement`
asserts absolute convergence of the coefficient, continuity in $X$, and
$C_{J(\cdot+u)}(X)=e(\langle u,X\rangle)C_J(X)$. It also asserts
absolute convergence and equality in both pairings
$$
 \int_A C_J(X)b(X)\,dX=\int_A J(t)\widehat b(-t)\,dt,
 \qquad
 \int_A C_J(X)\overline{b(X)}\,dX=\int_A J(t)\overline{\widehat b(t)}\,dt.
$$
`heightPairing` uses the first formula, as in Mœglin–Waldspurger V.1.2.
Waldspurger §6.4 uses the second one. The statement includes the pointwise
identity $\widehat{\bar b}(-t)=\overline{\widehat b(t)}$ relating them.

## Projected cutoffs

Let $p:A\to B$ and $i:B\to A$ be adjoint real linear maps between
finite-dimensional real inner product spaces. Assume $J$ on $A$ and $b$
on $B$ are continuous and integrable, with $t\mapsto\widehat b(-t)$
integrable. `ProjectedFourierStatement` asserts that `spectralCutoff`
$$
 S(u)=\int_B J(u+i(t))\widehat b(-t)\,dt
$$
is integrable in $u$ and $C_S(X)=C_J(X)b(pX)$ at every $X$. This part
only needs absolute convergence of the double integral, which implies
convergence of the inner integral for almost every $u$. Lean uses the
total Bochner integral. If $C_J$ is integrable, the statement further
gives integrability of $\Psi(X)=C_J(X)b(pX)$ and $S(u)=\widehat\Psi(u)$
for every $u$.

The identities follow by translating in $A$, interchanging integrals and
inverting the transform of $b$. For $p=i=1$, $S(u)$ is the bilinear
pairing at the twist by $u$, giving the Fourier step in V.1.2 (4).
With $A=\mathcal A_{\tilde L}$ and $B=\mathcal A_{\tilde M}$ the last
identity gives the integral representation used after descent, with the
unconjugated cutoff of V.1.2. Compactness of the support of $\Psi$ in
that application also needs the complementary projections and support of
the descended test. No such compactness is asserted here.

## Sources

- J.-L. Waldspurger, *La formule des traces locale tordue*,
  `waldspurger-2012-formule-traces-locale-tordue`, arXiv v2,
  SHA-256 `1b9968515769449494c58d418cd3ddf79bbeed48f2b8b4ff02d2de8d81abc89d`,
  §1.2 pp. 5–6, §6.4 pp. 133–135, (6) and the proof of (8).
- C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des traces
  tordue*, vol. 1, `moeglin-waldspurger-2016-twisted-stabilization-1`,
  SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`,
  V.1.2 pp. 470–472, the definition of $\varphi_{f,b}$, the integral for
  $\phi_{f',b,\tau}$ and the derivation of (4).
