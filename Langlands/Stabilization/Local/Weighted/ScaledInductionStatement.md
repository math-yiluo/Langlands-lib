# The direct limit for induction with a system

`ScaledInductionLaws` gives the direct limit calculation of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, II.1.7, pp. 199–201, including the determinant rearrangement (5) on p. 200 and the estimate used in (12), p. 203. II.1.9, p. 212, extends this proof to a system $B$. The input estimates are the system versions of II.1.7(2)–(3), p. 198, as in II.1.9(4)–(6), pp. 210–211.

Assume `ScaledInterval.Valid`, ordinary finite descent at the ambient group, compact test splitting at the translated points, and `LowerChart` for the measured systems on the intervals above each $l$. For $t$ in general position sufficiently close to one, the assertion is

$$\phi_{p,x}(t)=
\sum_l d_{\bot,\top}(m,l)\sum_k r^k_\top(p,t,B)\,I^l_k(tp,x_l),\qquad
y_{p,x}=\sum_l d_{\bot,\top}(m,l)I^l_\top(p,B,x_l).$$

Here $\phi$ uses the induced family on $A_m$ and the sum over $r\le m$ described in `ScaledInduction`. The row $I^l_k$ is the ordinary translated row, extended by zero outside $l\le k$. The value $I^l_\top$ is the measured comparison at the point. The test $x_l$ is the normalized constant term, and $d$ is the absolute Euclidean Jacobian of addition from $(A_\top\cap A_m^\perp)\oplus(A_\top\cap A_l^\perp)$ to $A_\top\cap A_\bot^\perp$, zero for a nonisomorphism.

There exists $s>0$ independent of $p,x$ such that $\phi_{p,x}(t)$ tends to $y_{p,x}$ with error bounded eventually by $C_{p,x}d_p(t)^s$, for the ambient scale $d_p$. The identification with the integral of the induced distribution requires the second, iterated limit.
