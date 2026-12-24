# From homogeneous terms to local derivative bounds

For a smooth chamber extension $f$ as in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, I.5.2, p. 124,
`RayJet.FlatThrough f m` means that the homogeneous terms of degrees
$0,\ldots,m$ at zero vanish. The estimates here concern the shrinking
neighborhoods used to localize such functions.

`derivative_homogeneous` recovers the full $n$th derivative by taking the
$n$th derivative of the normalized homogeneous term. Differentiating the
diagonal of the multilinear map gives a sum over permutations. Symmetry
of the derivative, from `Langlands.Analysis.SmoothIteratedFDerivSymm`,
makes all terms equal. The factor $1/n!$ cancels the number of terms.
It follows that all derivatives through order $m$ of a function satisfying
`FlatThrough f m` vanish at zero.

For $j+r\le m+1$, `FlatThrough.bound` proves
$\|D^j f(x)\|\le M\|x\|^r$ near zero for some $M\ge 0$.
Continuity gives the case $r=0$. For the induction step, bound the
derivative of $D^j f$ on the closed ball of radius $\|x\|$ by applying
the previous bound to $D^{j+1}f$. The mean value inequality and
$D^j f(0)=0$ give the extra power of $\|x\|$. Each step uses only
finite-order differentiability near the origin as supplied by
`ContDiffAt ℝ ∞ f 0`. `FlatThrough.bound_ball` gives the resulting
uniform estimate $M t^r$ for $\|x\|\le t$ and all sufficiently small
positive $t$.
