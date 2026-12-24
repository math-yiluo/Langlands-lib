# Full-Levi approximation for real distributions

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1 (2016), V.6.2, pp. 565–566, V.6.3, p. 568 and V.6.4, p. 569,
characterize a linear map by a weak expansion over the Levis containing
$\tilde M$. When $\tilde M=\tilde G$, the sum has just one term and the
weighted pairing is evaluation. In V.6.2, remark (2), the coefficient
map is the identity. In V.6.3, remark (2), and the remark following the
proposition in V.6.4 it is the natural inclusion. The stable case uses
$S$ in place of $I$.

`RealFullApproximationStatement` treats this term on the real invariant
quotient of a `KOrbital.Component` and the auxiliary stable quotient of a
`RealStable`. Fix dual Haar coordinates, so evaluation pairs a functional
on the quotient with a test class and carries no further measure factor.
Write $\pi$ for the quotient projection. The displacement $b(H)$ can be
any smooth central family with $b(0)=1$, in particular the split central
exponential in the full-Levi formula. On auxiliary tests it is taken
upstairs. The pullback is $T_Hf(x)=f(b(H)x)$, with the inverse auxiliary
character convention of `ArchTest.auxiliary`.

For any subspaces $D_0\subseteq D$ of the continuous dual and $d\in D_0$,
write $i$ for inclusion and $z(H)$ for evaluation of a lift in
$\mathrm{logFunctions}\otimes D$. The assertion `FullExpansion` is
\[
     H\longmapsto z(H)(\pi(T_H f))\ \sim_w\ H\longmapsto (i d)(\pi f)
     \qquad\text{for every raw test } f.
\]
`FullGermLaw` characterizes this condition by $[z]=[1\otimes i d]$.
Consequently the expansion is independent of the lift and determines a
unique linear map $\xi$ with a lift for each $d$. When the restricted
roots vanish, evaluation identifies the coefficient space with $D$ and
carries $\xi$ to $i$. Taking $D_0=D$ gives the identity.

The statement allows arbitrary continuous distribution subspaces because
translation estimates and detection on the quotient use only continuity
and surjectivity of the projection. Thus it applies in particular to
orbital subspaces in these coordinates. It makes no assertion defining
the transfer-generated spaces, choosing exponential lifts through a
central extension, or calculating the terms for proper Levis.
