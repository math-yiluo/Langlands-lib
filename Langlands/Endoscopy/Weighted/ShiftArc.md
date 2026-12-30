# Admissible sequences for logarithmic expansions

The comparison of weighted distributions in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.4.6–8,
pp. 306–309 uses equivalence modulo errors on general-position domains
as in II.3.1, pp. 276–278. This module derives a sequential test for
the constant term under the direction hypothesis of `LogLine`.

Let $F$ be a characteristic zero nonarchimedean local field. Write $A$
for its residue-normalized absolute value and
$r(b)=\sum_i A(b_i-1)$ for `coordinateRadius`. A `ShiftArc F S` is a
sequence $b_k$ of torus points tending to one such that

* for some $c>0$, eventually $c r(b_k)<A(\alpha(b_k)-1)$ for all
  $\alpha\in S$,
* every function with a given logarithmic constant term agrees on a
  tail with a polynomial in $k$ taking that value at zero.

The second condition is about representatives with `HasConstantTerm`.
The tail can depend on the representative.

## The distance estimate

For any integer $n$, `zpow_distance` gives
$A(x^n-1)=A(n)A(x-1)$ near one. For positive powers the geometric
sum tends to $n$ and hence has locally constant absolute value.
Inversion preserves distance to one for units of absolute value one.
The zero exponent gives zero on both sides.

Take a `LogLine` with direction $w$ and common factor $d$. For a point
$b$ in its image let $n=\sum_i\alpha_i w_i$. Then
$b_i^n=\alpha(b)^{w_i}$. Since $n/d$ is a unit at the residue prime,
$A(n)=A(d)$. Applying the distance formula on both sides near the identity
and summing gives

$$
A(d) r(b)=B A(\alpha(b)-1),\qquad B=\sum_i A(w_i).
$$

This argument needs only the image point to be near one. Finiteness
gives the identity simultaneously for all the characters. Away from
their walls the positive choice $c=A(d)/(B+1)$ gives the required strict
inequalities. Thus when the residue characteristic exceeds five the
sequence from `LogLine.recovery` supplies a `ShiftArc`.

## From representatives to expansions

`ShiftArc.Approximates` means $f(b_k)-P(k)\to 0$ for a complex
polynomial $P$. The admissible domain gives the bound $C r(b_k)^s$ for
the difference between a function admitting an `Expansion` and its
representative, for some $s>0$. This tends to zero. Consequently
`ShiftArc.expansion` recovers a polynomial for the original function
with the same value at zero. If two such functions agree eventually
on the sequence, the polynomial difference tends to zero on the
natural numbers. A nonconstant polynomial grows in norm there and
a constant with this limit is zero. This proves `ShiftArc.unique`.
