# Proper induction at the Arthur element in product coordinates

This reduction uses the packet normalization and the induction setting of
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and
co-tempered A-packets*, arXiv:2410.13504v3, §§1.6 and 1.10. It combines
the [ordinary induction trace formula](../SimultaneousTransfer/OrdinaryInductionTrace.md)
with the [finite expansion criterion on identity-component tests](IdentityExpansion.md).
The trace formula and the packet comparison below are hypotheses.

## The residual test

Fix a proper induction $p$ with target $x$, residual parameter $y$, general
linear product $M$ and parabolic model $P$. An `OriginChart` supplies a Haar
measure on $M$ and [coordinates](InductionCoordinates.md) for the product Levi
$M\times H_y$ carrying its product measure. The component condition relates
the ambient component of the integrand to the component on $H_y$. For a test
$f$ supported on the identity component of $H_x$, `residual` is the normalized
constant term evaluated in its first variable against the character of the
actual general linear inducing representation $\rho$,

$$
 f_0(z) = \Theta_\rho\bigl(a\mapsto f_P(a,z)\bigr).
$$

`Coordinates.descend_zero` ensures this is supported on the identity component
of $H_y$. `Comparison` requires equality of the normalized packet distributions
at their respective Arthur elements on $f$ and $f_0$ for every such $f$.

## Passing to actual induced characters

The ambient group is nonarchimedean. The trace argument uses second countability
of the ambient and residual groups and of each general linear factor. For each
residual class $c$ in the packet support the compact quotient gives admissibility
of $I_c=\operatorname{Ind}_P(\rho\boxtimes c)$. `OriginChart.trace` applies the
ordinary formula in coordinates. A finite tensor expansion of the constant term
and `Generic.externalTrace` identify the resulting product trace with
$\Theta_c(f_0)$ by linearity of partial evaluation.

`Comparison.induction` multiplies both packet distributions by their common
index, using `residual_kind` even when the residual degree is zero. The Arthur
shift makes both character sums unsigned. The resulting identity is

$$
 \sum_{j\in\mathrm{Occ}(y)}\Theta_{I_{c_j}}(f)
   = \sum_{k\in\mathrm{Occ}(x)}\Theta_{\pi_k}(f).
$$

Properness gives positive target degree, so the target subgroup has index one
or two. `IdentityExpansion.length` gives finite length for every $I_c$ on the
residual support since each such class has an occurrence. If all these $I_c$
are unitarizable, `IdentityExpansion.unitary` gives unitarity of every target
member. The proof uses no composition factors outside the residual support and
makes no conclusion about pairing individual occurrences.
