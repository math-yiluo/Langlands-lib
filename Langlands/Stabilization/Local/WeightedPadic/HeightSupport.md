# Height support of coefficients of p-adic traces and weighted characters

Waldspurger, *La formule des traces locale tordue* (arXiv:1205.1100v2),
§6.4, pp. 132–134, defines the Fourier coefficients
$$
I^{\tilde G}(\tilde\pi,X,f)=\operatorname{mes}(i\mathcal A^*_{\tilde G,F})^{-1}
\int_{i\mathcal A^*_{\tilde G,F}} I^{\tilde G}(\tilde\pi_\lambda,f)\,
e^{-\langle\lambda,X\rangle}\,d\lambda
$$
of a character, and in the same way $J^{\tilde G}_{\tilde M}(\tilde\pi,X,f)$
for a weighted character with $\lambda\in i\mathcal A^*_{\tilde M,F}$. Assertion
(4) says that multiplying $f$ by $b\circ\tilde H_{\tilde G}$ multiplies the
coefficient at $X$ by $b(X)$; the second assertion of (6) says that
multiplying $f$ by $b\circ\tilde H_{\tilde G}$ multiplies the weighted
coefficient at $X\in\tilde{\mathcal A}_{\tilde M,F}$ by $b(X_{\tilde G})$, where
$X_{\tilde G}$ is the projection of $X$. This module states both for a
nonarchimedean field, in the height charts of `AlmostCompact`. The
coefficients are written as the integrals
$\int e^{-\langle\lambda,X\rangle}T(\lambda)\,d\sigma$ against the
probability Haar measure $\sigma$ on the torus `RealTorus Λ`, with
$\lambda=i\mu$ and $e^{-\langle\lambda,X\rangle}$ written `phase (-X) μ`; these
are the coefficients `heightCoefficient` of the module `WeightedPadic.Phi`.

## Weighted characters

Let $G$ carry a `HeightChart` $C$ with heights in a full lattice $\Gamma$ of a
real vector space $E'$ (the ambient heights $\mathcal A_{\tilde G,F}$), and let
$\Lambda$ be a full lattice of $E$ (the Levi heights $\mathcal A_{\tilde M,F}$),
with $p:\Lambda\to\Gamma$ the projection of heights. A homomorphism
$\iota$ from the torus of $\Gamma$ to the torus of $\Lambda$ satisfies
`DualProjection p ι` when
$$
e^{\langle\iota\nu,X\rangle}=e^{\langle\nu,p(X)\rangle}
$$
for all $X\in\Lambda$ and $\nu$; it is the inclusion
$i\mathcal A^*_{\tilde G,F}\to i\mathcal A^*_{\tilde M,F}$. A family $J$ of linear
forms on compact tests of $G$, indexed by the torus of $\Lambda$, is
`CentralEquivariant C ι J` when
$$
J(\mu+\iota\nu)\big((1_{y}\circ\tilde H_{\tilde G})f\big)
  =e^{\langle\nu,y\rangle}\,J(\mu)\big((1_{y}\circ\tilde H_{\tilde G})f\big)
$$
for every ambient height $y\in\Gamma$, where $1_y$ is `point y`. For the
weighted character $J(\mu)=J^{\tilde G}_{\tilde M}(\tilde\pi_\lambda,\cdot)$ this
expresses that twisting by $\nu\in i\mathcal A^*_{\tilde G,F}$ twists the induced
representation by a character of the ambient height and leaves the weight
operator unchanged.

The first part of `HeightSupportStatement` assumes that both lattices are
full, that $\iota$ is dual to $p$, that $\mu\mapsto J(\mu)(f)$ is continuous
for each $f$, and that $J$ is centrally equivariant. It asserts:

* the coefficient at $X$ of $J$ on $(1_y\circ\tilde H_{\tilde G})f$ vanishes when
  $p(X)\ne y$;
* for every $b:\Gamma\to\mathbb C$, the coefficient at $X$ of $J$ on
  $(b\circ\tilde H_{\tilde G})f$ is $b(p(X))$ times the coefficient at $X$ of
  $J$ on $f$.

The second item is the second assertion of (6), in the form of the
hypothesis `WeightedSupport` of `WeightedPadic.Phi`.

## Traces on the Levi

Let $M$ carry a chart $D$ with heights in a full lattice $\Lambda$ and let
$O$ be an `OrbitalChart` on $D$. Suppose a family $T$ of linear forms on
the compact orbital classes `O.compact.Q` is given on representatives by
the twisted trace `imaginaryTrace` of the module `HeightCutoff`:
$T(\mu)$ evaluated at the class of $\varphi$ is the trace of
$\rho_\mu(\varphi)\circ e^{\langle\lambda,o\rangle}A$, where $\rho_\mu$ is the
twist of an admissible representation $\rho$ by the imaginary character of
the height, $A$ is an endomorphism (the value of the twisted action at the
chart origin) and $o$ is the chart origin. The second part asserts:

* for every $b:\Lambda\to\mathbb C$, the coefficient at $X$ of $T$ on the
  class of $(b\circ\tilde H_{\tilde M})\varphi$ is $b(X)$ times the coefficient
  at $X$ of $T$ on the class of $\varphi$, which is (4) for $\tilde M$ and the
  hypothesis `TraceSupport` of `WeightedPadic.Phi`;
* $\mu\mapsto T(\mu)(q)$ is continuous for every class $q$, the continuity
  required in the hypothesis `TraceSeparates` of `WeightedPadic.Phi`.

This file states the theorem and does not prove it. Because $\Lambda$ is
discrete, a compact test meets only finitely many heights, so the
coefficients reduce to finite sums. In the intended proof, the first part
follows from the invariance of $\sigma$ under translation by $\iota\nu$; the
second follows from the Fourier recovery formula of
`Spectral.HeightCutoffStatement`, as in Waldspurger's proof of (4).
