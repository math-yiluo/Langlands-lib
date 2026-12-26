# Paley–Wiener realization of localized weighted characters

This is the nonarchimedean argument of Waldspurger, *La formule des traces
locale tordue*, arXiv:1205.1100v2, §6.4 (7)–(9), pp. 134–136, using the two
forms of twisted Paley–Wiener in §§6.1–6.2, pp. 128–130. The result supplies
`LocalizedRealization` in `WeightedPadic.Phi`. It also supplies
`TraceSeparates` and `WeightedContinuous` for the same spectral family.

## Spectral input

Let $M$ be the Levi and $G$ the ambient group. Both are Hausdorff, locally
compact and totally disconnected. The Levi height chart has values in a
full lattice $\Lambda$. Fix the orbital chart $O$ over it. The compact
invariant quotient is `O.compact.Q`. We use the torus `RealTorus Λ` and
its probability additive Haar measure $\sigma$, with
$e_X(\mu)=$ `phase X μ`. All twists use compatible origins as in §2.6.

In `TemperedModel` the complex vector space $V$ plays the role of virtual
tempered classes with the twisted character relations imposed. The
classes $x_i$ of `rep` and their imaginary twists $t_\mu x_i$ span $V$.
The operators $t_\mu$ form a linear action of the torus. Both the
ordinary trace $\operatorname{tr}(x,q)$ on compact invariant classes
and the weighted character $J(x,f)$ on compact ambient tests are
bilinear. The spectrum at $(i,\mu)$ evaluates these forms at $t_\mu x_i$.
Thus any linear relations between classes in this model are respected
by both forms. For the intended use, the relations include additivity,
the scalar relations and vanishing from §2.7 used on p. 134.

For each $j\in T$, `InducedOrbit` gives a full lattice $\Gamma_j$ and
an induced family $u_j(\nu)\in V$ parametrized by its imaginary torus.
It represents induction to $\tilde M$ of an elliptic family on a Levi
$\tilde L$. With $q:\Gamma_j\to\Lambda$ and its dual homomorphism $\iota$
we require
$$
 e_Y(\iota\mu)=e_{qY}(\mu),\qquad
 t_\mu u_j(\nu)=u_j(\nu+\iota\mu).
$$
The set `noFixed H` records the classes on which vanishing is tested
for level $H$. In the application take the images of representations
with no nonzero $H$-fixed vector.

## Hypotheses

* `Regular` requires the two forms on every $t_\mu x$ to be continuous
  in $\mu$ for fixed test and class $x$.
* `FiniteAtLevel` gives, for each compact open $K$ of $G$, a compact
  open $H$ of $M$ and a finite subset $A$ of $T$. For every
  $K$-bi-invariant $f$, $J(t_\mu x,f)$ vanishes on `noFixed H` for
  every $\mu$, and $J(u_j(\nu),f)$ vanishes for $j\notin A$ at all
  $\nu$. These are the two support requirements used on pp. 134–135.
* `PaleyWiener` assumes separation on `O.compact.Q` by the traces on
  $V$. It also assumes the following realization principle. For each
  $H$ there is one compact open $U$ of $M$ realizing every linear
  functional on $V$ vanishing on `noFixed H`, supported on finitely
  many inducing families and trigonometric polynomial on every family.
  Realization means equality on **all** of $V$ with the trace of the
  class of a $U$-bi-invariant compact test. This formulation combines
  the level complement in §6.1 with restriction to elliptic families
  in §6.2. In the application the Weyl and scalar identifications of
  the presentations hold in $V$, so evaluation of a linear functional
  respects them.
* For each $j,f$ a `DescentSeries` is assumed to exist. It expresses
  $J(u_j(\nu),f)$ as
  $$
    \sum_m d_m\sum_{Y\in\Gamma_j} c_m(Y)e_Y(\nu)
  $$
  with finitely many $m$ and absolutely summable coefficients for
  each $m$. Whenever $d_m\ne0$, the support of $c_m$ projects to a
  finite set under $q'_m$, and $(q,q'_m)$ is injective. These are the
  inputs of `WeightedPadic.ProjectedFourierStatement`. In §6.4 they
  arise from Lemma 5.4(iv), the Jacobians $d_m$, and (6) for the
  descended weighted characters. The $d_m$ weight the separate series.

## Statement

For a compact test $f$ and finitely supported $b:\Lambda\to\mathbb C$ put
$$
 J_X(x,f)=\int e_{-X}(\mu)J(t_\mu x,f)\,d\sigma(\mu),\qquad
 a_{f,b}(x)=\sum_X b(X)J_X(x,f).
$$
The latter is `localized`, with $b$ denoting Waldspurger's conjugated
cutoff. The sum uses counting measure in lattice coordinates.

`PaleyWienerRealizationStatement` asserts trace separation and continuity
of both spectral families, linearity of $a_{f,b}$ on $V$, polynomiality
of its restrictions to all $u_j$, and
$$
 a_{f,b}(t_\nu x)=\sum_X b(X)J_X(x,f)e_X(\nu).
$$
For each $K$ there is a single $U$ such that for every $K$-bi-invariant
$f$ and every such $b$ a $U$-bi-invariant compact $\varphi$ on $M$
realizes $a_{f,b}$ on all $V$. Finally `LocalizedRealization` asserts
the uniform existence of compact representatives for the coefficient
identity (9)
$$
 I_X(x_i,\varphi)=J_X(x_i,f)b(X)
$$
simultaneously for all $i,X$. Here $I_X$ is the same negative-phase
integral applied to the trace on the compact orbital class of $\varphi$.

The argument uses continuity on the compact torus for integrability and
linearity, Haar translation for the twist formula, and the projected
Fourier calculation for polynomiality. The shift of an induced parameter
stays in the same family. Hence the two vanishing conditions survive
localization. Applying the level complement with the resulting $H$
fixes $U$ before $f$ or $b$ is chosen. Fourier orthogonality then gives
(9) for the same realizing test. Separation follows from the spanning
condition and injectivity of the trace transform. This file states the
implication. It assumes the spectral model, descent expansions, regularity,
level finiteness and Paley–Wiener theorem.
