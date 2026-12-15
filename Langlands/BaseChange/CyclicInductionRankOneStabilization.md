# Translation of stabilized test values in rank one

`CyclicInductionRankOneStabilization` concerns a sequence of Schwartz–Bruhat
tests on $G=\mathrm{GL}_1(F)$ supported on units, with $F$ a characteristic
zero nonarchimedean local field. Fix a unit $a$ and a complex scalar $c$.
Assume each irreducible discrete series either has traces tending to zero on
the sequence or acts by $c$ at $a^{-1}$. If the sequence stabilizes from
index $k$ on neighborhoods of the units $x$ and $ax$, then
$g_k(ax)=c g_k(x)$.

This is a consequence of `cyclicInductionRegularStabilization`. The proof
`cyclicInductionRankOneStabilization` applies it to the difference
$g_j(a\,\cdot)-c g_j$. All points are regular elliptic, and the difference
is supported on units. Each discrete series acts through a character since
the group equals its center. By `distribution_leftTranslate_of_scalar`, the
traces on the differences tend to zero in the first case and vanish in the
second. The two local stabilization assumptions give local stabilization of
the differences near $x$. The orbital integral of a function is its value
times the mass of the quotient, since conjugation is trivial. Compatibility
makes this mass nonzero on the one-point space, so orbital vanishing implies
the claimed identity of values.
