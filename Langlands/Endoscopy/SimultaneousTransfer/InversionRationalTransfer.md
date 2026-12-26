# Simultaneous transfer on the rational inversion chart

This gives `NonarchimedeanStatement` for the [algebraic source](InversionSource.md)
of the inversion example. The source conventions follow Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1,
I.1.3 p. 5, I.2.4 pp. 34–35 and I.4.11(i) pp. 95–96
(`moeglin-waldspurger-2016-twisted-stabilization-1`). This is a derived
special case. The target uses the reduced coordinates of [Inversion](Inversion.md),
with quadratic characters as data, scalar point tests and trivial actions.
The calculation here does not construct general endoscopic data or identify
the character formula with a general cohomological factor construction.

Let $F$ be a nonarchimedean local field of characteristic zero in universe
zero, with any Borel Haar measure on $F^\times$. Let $s$ be the scalar
coordinate on $G(F)=\mathbb G_m(F)$ and $A=F^\times/(F^\times)^2$.
`rationalRep` lifts $a\in A$ to a regular point $p_a$ with scalar coordinate
`rep a`. Every regular point is rationally twisted conjugate to exactly
one of these representatives by `rational_conjugate_iff` and `cls_rep`.

`rationalValues` evaluates the quotient of Schwartz–Bruhat tests by the
common kernel of **all** normalized regular orbital forms. Equality at the
$p_a$ implies equality everywhere by `normalized_eq` and invariance of the
scalar forms. Surjectivity onto $\mathbb C^A$ follows by independent
prescription in the scalar chart and the inverse test isomorphism.
Composing with the inverse of `values` gives `scalarQuotient`, which takes
the class of $f$ to the class of $f\circ s^{-1}$.

`rationalDiagram` retains the point targets and empty proper Levi index of
the inversion torus. `rationalRows` uses a finite sum of singleton
coefficients at the actual regular representatives. At $p_a$ its coefficient
is

$$
  \sqrt{D^{\widetilde G}(1\theta)}\,\chi(a)\,[G^{p_a\theta}(F):G_{p_a\theta}(F)]^{-1}.
$$

Here the first factor is $r=\sqrt{|2|_F}$ by `discriminant`, and the index
is two by `index_eq`. Expansion of the finite linear combination and
`Source.inv_index_mul_normalized` identify the row with
$r\sum_{a\in A}\chi(a) I_{\rm full}(p_a,f)$ (`rational_row`).

`rationalTransform` composes `scalarQuotient` with the [finite Fourier
isomorphism](InversionTransfer.md). By `transform_full` and `fullIntegral_eq`
it satisfies these matching equations. Evaluation at the unique point of
each target determines its class, hence the equations imply uniqueness.
The map is an isomorphism. The projected space and the cuspidal target are
both the entire product as in the scalar diagram, and the source cuspidal
space is the whole quotient because there are no proper occurrences.
These facts give `rational_transfer`.
