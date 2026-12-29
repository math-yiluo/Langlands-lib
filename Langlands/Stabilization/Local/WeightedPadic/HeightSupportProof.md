# Height support of p-adic weighted characters and Levi traces

`Langlands.Stabilization.Local.WeightedPadic.heightSupport` proves
[`HeightSupportStatement`](HeightSupport.md). Its two multiplier laws are the
nonarchimedean versions of Waldspurger, *La formule des traces locale tordue*,
§6.4 (4), pp. 132–133, and the second assertion of (6), pp. 133–134
(arXiv:1205.1100v2, `waldspurger-2012-formule-traces-locale-tordue`, SHA-256
`1b9968515769449494c58d418cd3ddf79bbeed48f2b8b4ff02d2de8d81abc89d`).
The weighted assertion takes continuity and `CentralEquivariant` as hypotheses.
The trace assertion assumes the family on the compact orbital quotient already
agrees on representatives with the specified `imaginaryTrace`.

Write $e_x(\mu)$ for `phase x μ`. The negative phase $e_{-X}$ in each Fourier
coefficient implements the sign of §6.4. Probability Haar measure incorporates
the inverse volume in the two formulas there. For a height chart, write $b f$
for `compactCut b f` and $f_y$ for the cut by `HeightChart.point y`.

## Why only the projected height contributes

Fix a Levi height $X\in\Lambda$ and an ambient height $y\in\Gamma$. On the
slice $f_y$ the integrand is $F(\mu)=e_{-X}(\mu)J(\mu)(f_y)$. For any
$\nu$ in the torus of $\Gamma$, `phase_add`, `DualProjection` and central
equivariance give
$$
 F(\iota\nu+\mu)
  = e_{-p(X)}(\nu)e_y(\nu) F(\mu)
  = e_{y-p(X)}(\nu) F(\mu).
$$
The last equality is `phase_sub_height`. Translation invariance of the Haar
integral over the torus of $\Lambda$ therefore gives
$e_{y-p(X)}(\nu)c=c$ for $c=\int F\,d\sigma$.

`zero_of_phase_invariant` averages this scalar identity over $\nu$, using the
probability Haar measure supplied by `spectralMeasure` for the full lattice
$\Gamma$. If $y\ne p(X)$, `integral_phase` makes the left side zero and the
right side integrates to $c$. This proves vanishing on every other slice.
The argument uses translation by each fixed $\iota\nu$ and needs no continuity
assumption on $\iota$.

For any compact test $g$, the function $\mu\mapsto e_{-X}(\mu)J(\mu)(g)$ is
continuous on a compact torus by `phase_continuous`, the continuity hypothesis
and `FullLattice.compact` for $\Lambda$. Hence it is integrable, so integration
defines a complex linear form $L$ on the tests. In
`multiplier_of_slice_vanishing`, `heightMultiply_expansion` gives one finite
set $S$ containing $p(X)$ such that $b f=\sum_{y\in S} b(y)f_y$ for every $b$.
Linearity and vanishing give $L(b f)=b(p(X))L(f_{p(X)})$. Taking the constant
multiplier $1$ identifies $L(f_{p(X)})$ with $L(f)$.

## Traces on the compact orbital quotient

Let $R$ denote `twistedDistribution dm ρ hρ A` and $[\varphi]$ the class of a
compact test. By the representative formula and the first part of
[`heightCutoff`](../HeightCutoffProof.md),
$$
 \int e_{-X}(\mu)T(\mu)([\varphi])\,d\sigma(\mu)=R(\varphi_X).
$$
The proof applies this twice. The pointwise identity
$(b\varphi)_X=b(X)\varphi_X$ and linearity of $R$ give the multiplier law.

For continuity, `mkQ_surjective` supplies one representative $\varphi$ of the
given class. `imaginaryTrace_eq_heightMultiply` incorporates the phase of the
chart origin into the height multiplier. With the finite expansion of this
fixed test, it gives
$$
 T(\mu)([\varphi])=\sum_{x\in S}e_x(\mu)R(\varphi_x).
$$
The same $S$ works for every $\mu$, so `continuous_finsetSum` and
`phase_continuous` give continuity in the imaginary parameter for every class.
