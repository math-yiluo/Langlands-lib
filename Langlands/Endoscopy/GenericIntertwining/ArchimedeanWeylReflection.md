# Reflection covariance of the Weyl integral

This derives the image condition for the absolute integrals of AGIKMS
(arXiv:2410.13504v3, §§1.2–1.3, §1.7 and Appendix A.6) from a symmetry
of the connected integration domain. It applies when both pairs are stable
under $\tau=\operatorname{Ad}(\epsilon)$ and $\tau(w)=wm$ with $m$ in the
source zero Levi. These geometric data are `WeylReflection`.

Let $A$ be the action in the source equation $F(g\epsilon)=A F(g)$.
The corresponding action on the target is
$$B=A\circ\sigma(m^{-1}).$$
Indeed $w^{-1}\epsilon w=m\epsilon$ in ambient coordinates and the
right covariance uses the inverse action. Applying $\tau$ twice gives
$\tau(m)=m^{-1}$. This proves that $B$ is involutive when $A$ is involutive
and intertwines the Levi action with its conjugate. Conjugating elements of
the target Levi by $w$ proves the intertwining equation for $B$. The split
maps commute with reflection because $m$ centralizes the split group and
`splitCoord` recovers each split vector from its exponential. Thus fixed
parameters map to fixed parameters and the target satisfies the extension
criterion of `ArchimedeanRestriction`.

On the left quotient, `changeVariables` sends $[n]$ to $[\tau(n)]$.
The intersection is preserved since $m$ normalizes the source radical.
For a measure compatible with Haar measures on the target radical and the
intersection, `map_eq` proves invariance under this change. It uses the
quotient automorphism formula from `QuotientAutomorphismProof` under its
local compactness, Borel, regularity and Haar hypotheses, including right
invariance on the intersection. Each of the two Haar scaling factors is
positive with square one by involutivity, so their quotient is one.

Write $k(f,x,[n])=f(x n^{-1} w)$. The source reflection equation and
zero-Levi covariance give
$$k(F_{1-b},\tau(x),[\tau(n)])=B k(F_b,x,[n]).$$
Under absolute convergence and the measure identity above, changing
variables and moving the bounded linear map through the Bochner integral
proves `compatible`. Consequently `integral_lift` applies on both charts.
For a reflected representative `integral_liftOuter` uses the same argument
with the source data after reflection.
