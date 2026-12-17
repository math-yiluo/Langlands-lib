# Divided powers across ranks

Appendix C.2 of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3,
defines each higher twisted derivative by iterating a rank-changing map and
dividing by a factorial. `GradedDerivative.operator` implements the linear
algebra of this convention for any family of complex vector spaces $V_n$
and linear maps $D_m:V_{d+m+d}\to V_m$. It is the endomorphism of
$\bigoplus_n V_n$ induced by $D_m$ on the summands of rank at least $2d$
and zero on lower summands. The family can include $V_0$.

For $k\geq 0$ the divided power is `Packet.divided`, namely the $k$-th
power of this operator divided by $k!$. `divided_succ` factors out the
first step and the extra scalar $1/(k+1)$ by the factorial identity.
Induction gives `divided_rank` when $n=m+2dk$ and `divided_above` when
$n<2dk$. The latter uses the zero rule as soon as the first step cannot
remove two blocks.

`toRank` projects the result on $V_n$ to $V_m$. Reinsertion recovers the
whole result in the prescribed rank by `lof_toRank`. Every other component
is zero by `toRank_zero`, and `toRank_succ` gives the recursion in these
coordinates. For $d>0$, `eventually_zero` combines bounds for single ranks
by a maximum under addition, using finite support of direct sum vectors.
These facts are over the complex numbers and make no integrality assertion.
