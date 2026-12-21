# Jacquet constituents under rational Aubert duality

This module derives a support consequence of rational involutivity and
Jacquet compatibility for use in `RationalExponentReflectionStatement`.
Write $\pi,\pi'$ also for their pullbacks to the rational point group. Let
$D_G$ denote its rational alternating operator, $r_J$ normalized Jacquet
restriction (`jac` on objects), and $D_{M_J}$ the canonical rational
alternating operator on the standard Levi $M_J$ (`leviOp`).

## Orienting the class identity

Suppose `IsAubertDual` gives $D_G[\pi]=z[\pi']$ with $z=(-1)^{|I|}$ for
the supplied series index $I$. Applying $D_G$ again gives
$[\pi]=zD_G[\pi']$ by `rationalInvolutivity`. This places the Jacquet
module in which the constituent was observed on the left. For a lift of
the longest representative at $J$, write $J'$ for the associated subset
and $t:M_J\to M_{J'}$ for `transport`. Apply $r_J$ and use
`canonicalRationalJacquetCompatibility` to obtain
$$
[r_J\pi]=z\,t^*D_{M_{J'}}[r_{J'}\pi'].
$$
`jacquet_class` supplies this equality and finite length of both actual
Jacquet modules. Pullback preserves finite length, and the standard
parabolic functors have the required finite-length properties by the
rational induction and Jacquet theorems.

## Detecting a term inside a standard Levi

For a standard Levi $M_K$, its alternating operator uses the parabolics
indexed by subsets $S$ of $K$. The parabolic, Levi and radical are the
corresponding standard subgroups restricted to $M_K$. The abbreviations
`innerDecomp`, `innerClosed` and `innerTerm` give the decomposition,
closedness of the radical and the functor $i_S r_S$ for this family.

`levi_detect_term` applies `detect_term` to an equality of the displayed
form with arbitrary finite-length objects $A,B$ in place of the two
Jacquet modules. It uses the standard Levi intersection and projection
results and the finite-length theorems for induction and Jacquet
restriction inside the Levi. Taking $K=J'$, an irreducible subquotient
$Y$ of $A$ gives an irreducible subquotient $X$ of $B$ with
$(t^{-1})^*Y$ occurring in $i_S r_S X$ for some $S\subseteq J'$.
Both $X$ and $i_S r_S X$ have finite length, the former by irreducibility
and the latter by preservation under the two functors. The standard Levi
case of `dynamicLeviFiniteLengthAdmissible` therefore gives admissibility
of both objects.
