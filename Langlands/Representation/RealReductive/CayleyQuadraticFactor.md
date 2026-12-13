# Recovering the two signs from a common discriminant

`exists_common_quadratic_factor` is an analytic lemma for the denominator comparison. The hypotheses model the two signed denominators after taking out $t$ and $|t|$. Their continuous quotients $F,F'$ satisfy

$$ (tF)^2=aW(Y,t^2), \qquad (|t|F')^2=a'W(Y,-t^2) $$

with nonzero constants and a real smooth function $W$. Assume only $F(0)\ne0$ for the leading terms.

The first identity gives $W(Y,0)=0$. Applying `GMFamily.smooth_factor_hyperplanes` to the last coordinate and taking a real part gives a smooth real $B$ such that $W(Y,q)=qB(Y,q)$. For $t\ne0$, cancellation now gives $F^2=aB(Y,t^2)$ and $(F')^2=-a'B(Y,-t^2)$. Continuity along the punctured axis gives both identities at the origin. In particular $B(0)$ and $F'(0)$ are nonzero.

Near zero take the positive square root of $B/B(0)$ and localize it with a smooth compact cutoff. The cutoff is obtained by applying `Real.smoothTransition` to twice a bump supported where the quotient is positive and equal to one at zero. Write $d$ for the resulting smooth function. The candidate $F(0)d(Y,t^2)$ has the same square as $F$ for small nonzero $t$, and their sum is nonzero near the origin by continuity. They therefore agree. The same argument applies to $F'(0)d(Y,-t^2)$. Taking $D=F(0)d$ leaves the single relative factor $F'(0)/F(0)$.
