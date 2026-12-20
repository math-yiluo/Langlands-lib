# Lifting an error by the common subgroup

The depth filtration and positivity on the wall let `lift_errors` apply root
translations successively while staying in the intersection of the two negative
unipotent subgroups.

This is a refinement of root elimination for the simple reflection in
`KostantCorrectionStatement`. For the linear forms $d$ and $\ell$ in
`KostantCorrectionChamber`, let $F_n$ be the sum of weight spaces of weights
$\alpha$ with $d(\alpha)>n$ and $\ell(\alpha)>0$. In Lean this submodule is
`errors a n`. The second inequality excludes zero weight. Every contributing
nonzero space then comes from a root, so a bound on the depths of the finite
root set gives $F_N=0$ for some $N$.

Write $H$ for the regular toral vector. For $v$ in one weight space in $F_n$,
regularity gives nonzero differential of its root on $H$.
`KostantRootAction.rootTranslation` supplies a group element $g$ taking $H$
to $H-v$. The element belongs to the common subgroup by `root_common`.
On a weight $\beta$ in $F_0$, the difference $\operatorname{Ad}(g)-1$ has
only weights $\beta+j\alpha$ for integers $j\ge1$. These have positive wall
degree and depth strictly greater than $n+1$ by integrality. By induction
on the sum of weight spaces, `raise` gives the same bound on all of $F_0$.

Consequently, for any $y\in F_0$, one can take $H+y+v$ to $H+y+q$ with
$q\in F_{n+1}$. The quantifier over $y$ makes this property additive in $v$.
To remove $b+d'$ one first keeps $y+d'$ as the extra summand while removing
$b$, then keeps $y$ plus the first error while removing $d'$. Thus the
property holds throughout $F_n$. Iterating to $N$ carries $H+e$ to $H$ for
any $e\in F_0$. Inverting the resulting product in the common subgroup gives
the direction required by `lift_errors`.
