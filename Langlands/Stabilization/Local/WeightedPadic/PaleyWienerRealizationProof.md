# Realizing a finite height localization at uniform level

`Langlands.Stabilization.Local.WeightedPadic.paleyWienerRealization` proves
[`PaleyWienerRealizationStatement`](PaleyWienerRealization.md). It gives the
compact-test step of J.-L. Waldspurger, *La formule des traces locale tordue*,
§6.4 (7)–(9), pp. 134–136, arXiv:1205.1100v2,
`waldspurger-2012-formule-traces-locale-tordue`, SHA-256
`1b9968515769449494c58d418cd3ddf79bbeed48f2b8b4ff02d2de8d81abc89d`.
The model supplies regularity, finiteness at each level, the twisted
Paley–Wiener theorem with its level complement, and descent series on
each inducing family. The proof works with these hypotheses on virtual
tempered classes. It stops at the coefficient identity for compact tests.

## Passing to virtual classes

Write $x_i$ for `P.rep i` and $t_\mu$ for `P.twist μ`. Restricting
`P.Regular` to $x_i$ gives continuity of the two families in `P.spectrum`.
If a compact orbital class $q$ has zero trace on every $t_\mu x_i$, the
kernel of $x\mapsto\operatorname{tr}(x,q)$ contains their span. This is
all of $V$ by `P.span`, so the injectivity clause of `P.PaleyWiener`
gives $q=0$.

Let $e_X(\mu)$ denote `phase X μ`. For a compact ambient test $f$, put
$$
 L_X(x)=\int e_{-X}(\mu)J(t_\mu x,f)\,d\sigma(\mu),\qquad
 a(x)=\sum_X b(X)L_X(x).
$$
Here $\sigma$ is probability Haar measure and $b$ denotes the multiplier
written $\bar b$ in (9). The integrand is continuous on the compact torus by
`phase_continuous`, regularity and `FullLattice.compact`. Its integrability
allows addition under the integral. Pulling a scalar out proves homogeneity.
`localized_linear` sums the resulting linear maps $b(X)L_X$ over the finite
support of $b$. Evaluating that sum gives `P.localized σ f b` since all
other summands vanish.

## Polynomiality and twists

For an inducing family $u(\nu)$, `P.commute` identifies $t_\mu u(\nu)$
with $u(\nu+\iota\mu)$. In `localized_polynomial` we apply
[`projectedFourier`](ProjectedFourierProof.md) to $W(\nu)=J(u(\nu),f)$
with the family's height projection $q$ and dual map $\iota$. The descent
series supplies the absolute summability, expansion, finite windows and
joint injectivity required there. The result gives both the expansion
$$
 a(u(\nu))=\sum_Y b(qY)\Big(\sum_m d_m c_m(Y)\Big)e_Y(\nu)
$$
and finite support of its coefficients, as required for (8).

On any virtual class $x$, `localized_twist` uses Haar invariance to
translate the integral defining $L_X(x)$ by $\nu$. Multiplication by
$e_X(\nu)$ cancels the factor $e_{-X}(\nu)$ contributed by the translation.
The action law gives $t_{\mu+\nu}x=t_\mu(t_\nu x)$, hence
$$
 a(t_\nu x)=\sum_X b(X)L_X(x)e_X(\nu).
$$

## Choosing a level and recovering coefficients

For an input level $K$, `FiniteAtLevel` gives a level $H$ of the Levi and
a finite set $A$ of inducing families. The level complement in `PaleyWiener`
then selects $U$ from $H$ before $f$ or $b$ is chosen. For every
$K$-bi-invariant $f$, all twisted evaluations in $L_X(x)$ vanish when
$x\in\mathrm{noFixed}(H)$. They also vanish for $x=u_j(\nu)$ with
$j\notin A$, since `P.commute` keeps the parameter in the same family.
Thus `localized_zero` gives both vanishing conditions on $a$. Together
with linearity and polynomiality these are the conditions for (7) in the
model. The realization clause gives a $U$-bi-invariant compact test
$\varphi$ whose trace agrees with $a$ throughout $V$.

`realized_coefficients` evaluates that trace on $t_\mu x_i$ and uses the
twist formula. To extract height $X$, `coefficient_expansion` adjoins $X$
to the finite coefficient support and integrates the finite sum against
$e_{-X}$. By `phase_sub_height` and `integral_phase` the integral of
$e_{-X}e_Y$ is one for $Y=X$ and zero otherwise. This also handles $X$
outside the support. The same $\varphi$ therefore satisfies (9) for all
$i,X$,
$$
 I_X(x_i,\varphi)=L_X(x_i)b(X),
$$
which is `P.spectrum.LocalizedRealization σ` at the chosen levels.
