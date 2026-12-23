# Height support for the semisimple equisingular formula

`TwistedHeightLaws` states the rational chart calculation of
Mœglin–Waldspurger, vol. 1, II.1.6, printed p. 197, used in the height
support property of II.1.7(1), printed p. 198. The exponential of each
height coordinate is the residue-normalized absolute value of the fixed
rational character. The chart maps onto the realized heights, with
$H(x)=H(y)$ precisely when $xy^{-1}$ belongs to the kernel. Twisted
conjugacy leaves the height unchanged.

Write $J$ for `ParabolicHeights.semisimpleJ` with its neutral centralizer
quotient and convex hull measures fixed as in `TwistedHeight`. At the
ambient height $a$ of the semisimple equisingular point, the statement is
$$J((b\circ H)f)=b(a)J(f).$$
Here $f$ is compactly supported so any function of height is allowed.
The slice extension agrees with $J$ on compact tests. More generally,
any compact test agreeing with an almost compact test on the height fibre
at $a$ gives the same integral as the slice extension. This includes any
finite height cutoff taking value one at $a$. These assertions concern
$J$ before subtraction of the proper Levi terms in the recursion for $I$.
The identities are algebraic identities for the given integrals and make
no separate convergence assertion.
