# The map $\phi_{\tilde M}$ to almost compact invariant tests, nonarchimedean case

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.6, pp. 197–198, introduce the space $C^\infty_{ac}(\tilde G(F))$
of functions with one compact open level whose product with every
finitely supported function of the height is compactly supported, and the
quotient $I_{ac}(\tilde M(F),\omega)$ of $C^\infty_{ac}(\tilde M(F))$ by the
common kernel of the regular orbital integrals. They then use Arthur's map
$\phi_{\tilde M}$ defined through weighted characters, referring for the
twisted case to Waldspurger, *La formule des traces locale tordue*
(arXiv:1205.1100v2), §6.4, pp. 132–137. This module states the
proposition of §6.4, together with the formulas (9) and (10) of that
section, for a nonarchimedean field in the height charts of the Library.

## Setting

Tests on the twisted spaces are written on the acting groups through
origin charts, as in the modules `AlmostCompact` and `OrbitalExtension`.
The Levi group $M$ carries a `HeightChart` $D$ whose heights lie in an
additive subgroup $\Lambda$ of a real vector space $E$; for the
application $E=\mathcal A_{\tilde M}$ and $\Lambda$ is the lattice
$\mathcal A_{\tilde M,F}$, with the torsor $\tilde{\mathcal A}_{\tilde M,F}$
identified with $\Lambda$ by the chart origin. The ambient group $G$
carries a chart $C$ with heights in $A$, and $p:\Lambda\to A$ is the
projection $X\mapsto X_{\tilde G}$ of heights. `C.ac` and `D.ac` are the
almost compact tests, `C.cut b` multiplies by $b\circ\tilde H_{\tilde G}$,
`C.compactCut` does so on Schwartz–Bruhat functions, `C.slice y` is the
compact slice at height $y$, and `C.includeTest` includes compact tests
among almost compact ones. An `OrbitalChart` $O$ on $D$ supplies orbital
forms $O_j$ with heights $h_j$; `O.compact.Q` and `O.almost.Q` are the
quotients of compact and almost compact tests by the joint kernel of these
forms, standing for $I(\tilde M(F),\omega)$ and $I_{ac}(\tilde M(F),\omega)$.
`O.component X x` is the compact class at height $X$ of an almost compact
class $x$.

Since $\Lambda$ is discrete, Waldspurger's smooth functions on heights
are arbitrary functions $b:\Lambda\to\mathbb C$, compactly supported ones
are finitely supported, and the dual group $i\mathcal A^*_{\tilde M,F}$ is
the compact torus `RealTorus Λ`. Write $\lambda=i\mu$ for $\mu$ in this
torus. With $\sigma$ the probability Haar measure,
$\operatorname{mes}(i\mathcal A^*_{\tilde M,F})^{-1}d\lambda=d\sigma$ and
$e^{-\langle\lambda,X\rangle}$ is `phase (-X) μ`. `heightCoefficient σ T X`
is the coefficient
$$
\int T(\mu)\,e^{-\langle\lambda,X\rangle}\,d\sigma(\mu)
$$
of a function $T$ on the torus at the lattice point $X$.

## Spectral data

A `WeightedSpectrum O G I` consists of two families indexed by $i\in I$
and $\mu$ in the torus:

* `trace i μ`, a linear form on `O.compact.Q`, standing for the trace
  $I^{\tilde M}(\tilde\pi_{i,\lambda},\cdot)$ of a tempered
  $\omega$-representation of finite length of $\tilde M(F)$;
* `weighted i μ`, a linear form on compact tests of $G$, standing for the
  weighted character $J^{\tilde G}_{\tilde M}(\tilde\pi_{i,\lambda},\cdot)$
  of §2.7.

Both families are read in chart coordinates: the factor
$e^{-\langle\lambda,x_0\rangle}$ of the chart origin $x_0$ is part of the
family, so that the coefficient at $X\in\Lambda$ is Waldspurger's
coefficient at $x_0+X$. `traceCoefficient` and `weightedCoefficient` are
the coefficients $I^{\tilde M}(\tilde\pi_i,X,\cdot)$ and
$J^{\tilde G}_{\tilde M}(\tilde\pi_i,X,\cdot)$ of §6.4.

The representation theory enters through five hypotheses.

* `TraceSupport` is §6.4 (4) on compact tests: the coefficient at $X$ of
  $(b\circ\tilde H_{\tilde M})\varphi$ is $b(X)$ times that of $\varphi$.
* `TraceSeparates` is the separation by tempered traces of Theorem 5.5
  (injectivity in Theorem 6.1): a compact class on which every trace
  vanishes is zero. It also requires the traces to be continuous in
  $\mu$. Together with Fourier uniqueness on the torus this gives the
  coefficient form (5) of the separation.
* `WeightedContinuous` requires continuity of $\mu\mapsto J^{\tilde G}_{\tilde M}
  (\tilde\pi_{i,\lambda},f)$ in chart coordinates for each compact test $f$.
  Waldspurger gives smoothness of the descended integrand on p. 133 of §6.4.
  Multiplication by the continuous phase preserves continuity, so each
  integrand is integrable on the compact torus. This gives additivity of
  the weighted coefficients in $f$ before gluing the height slices.
* `WeightedSupport C p` is the second assertion of §6.4 (6) on compact
  tests: the coefficient at $X$ of $(b\circ\tilde H_{\tilde G})f$ is
  $b(X_{\tilde G})$ times that of $f$.
* `LocalizedRealization` is the output of the Paley–Wiener step of the
  proof: for each compact open subgroup $K$ of $G$ there is a compact open
  subgroup $L$ of $M$ such that for every $K$-bi-invariant compact test $f$
  and finitely supported $b$ there is an $L$-bi-invariant compact test
  $\varphi$ with
  $$
  I^{\tilde M}(\tilde\pi_i,X,\varphi)=J^{\tilde G}_{\tilde M}(\tilde\pi_i,X,f)\,b(X)
  $$
  for all $i$ and $X$. This is (9) for $\varphi=\phi_{\tilde M}(f,b)$ with
  the level control of p. 135. Waldspurger writes $\bar b(X)$ in (9);
  since $b$ ranges over all finitely supported functions, the two forms
  are equivalent. In the source the realization comes from (7), (8), the
  descent formula of Lemma 5.4(iv), Theorem 6.1 and its complement.

On almost compact tests the coefficients are defined through height
slices, as after (4) and (6): `almostTraceCoefficient` evaluates at the
compact component of height $X$, and `almostWeightedCoefficient` at the
compact slice of ambient height $X_{\tilde G}$. `Represents Φ` is the
identity
$$
I^{\tilde M}(\tilde\pi_i,X,\Phi f)=J^{\tilde G}_{\tilde M}(\tilde\pi_i,X,f)
$$
for all almost compact $f$, all $i$ and all $X$, and
`weightedCharacterPhi` selects $\Phi$ from unique existence.

## The statement

`WeightedCharacterPhiStatement` assumes that $\Lambda$ is a full lattice,
that $\sigma$ is the probability Haar measure, and the five hypotheses
above. It asserts:

* there is exactly one complex linear map $\Phi$ from `C.ac` to
  `O.almost.Q` satisfying `Represents`; this is the proposition of §6.4;

and, for the selected map $\phi_{\tilde M}$:

* (10): if $g=(b\circ\tilde H_{\tilde G})f$ for almost compact $f$ and $g$,
  then $O_j(\phi_{\tilde M}(g))=b(p(h_j))\,O_j(\phi_{\tilde M}(f))$ for
  every $j$, so $\phi_{\tilde M}(g)$ and
  $(b\circ\tilde H_{\tilde G})\phi_{\tilde M}(f)$ have the same image in
  $I_{ac}$;
* uniform level: for each compact open $K\subset G$ there is a compact open
  $L\subset M$ such that $\phi_{\tilde M}(f)$ has an $L$-bi-invariant
  almost compact representative for every $K$-bi-invariant $f$, as in the
  proof on p. 136;
* agreement with (9): if a compact test $\varphi$ on $M$ satisfies
  $I^{\tilde M}(\tilde\pi_i,X,\varphi)=J^{\tilde G}_{\tilde M}(\tilde\pi_i,X,f)\,b(X)$
  for all $i$ and $X$, then
  $O_j(\varphi)=b(h_j)\,O_j(\phi_{\tilde M}(f))$ for every $j$;
* the orbital forms extend to almost compact tests by cutoff: if
  $b(h_j)=1$ and $g=(b\circ\tilde H_{\tilde M})f$ is compact, then
  $O_j(g)$ is the value of the almost compact orbital form at $f$, as in
  the remark on p. 132 and in II.1.6;
* the weighted coefficients extend in the same way: if $b(X_{\tilde G})=1$
  and $g=(b\circ\tilde H_{\tilde G})f$ is compact, then the coefficient at
  $X$ of $g$ equals `almostWeightedCoefficient` at $f$.

This file states the theorem and does not prove it. The construction of
the weighted characters, the descent formula and the twisted Paley–Wiener
theorem are not part of the statement: they enter only through
`WeightedSpectrum` and the five hypotheses. The intended proof follows
the gluing on p. 136, where the partition of unity becomes a sum over
single heights because $\Lambda$ is discrete.
