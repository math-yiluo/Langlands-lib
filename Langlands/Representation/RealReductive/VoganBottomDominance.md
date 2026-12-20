# Dominance away from the compact Levi roots

Write $C=K^\circ$ for the connected compact model. On a Cartan $T$ of $C$ write $p(Y)=-iY$ using the identification with the original compact Lie algebra. `IsTransferWeight` requires a nonzero simultaneous eigenvector for the compact Levi type on lifts of all $p(Y)$. After addition of the transfer trace the eigenvalue must be $-i\lambda(Y)$. This condition includes existence of the lifts.

Let $D$ lie in the closed chamber, with $p(D)$ the grading point. For a fine compact label and such a weight, `transfer_grade` identifies $\operatorname{Im}\lambda(D)$ with the real part of the bottom scalar including the twist. It compares the two scalar actions on the same nonzero vector.

For a simple positive compact root $\alpha$ with $t=\operatorname{Im}\alpha(D)>0$, `model_reflect` uses the compact root plane representative in $C$ and the adjoint formula in the ambient algebra. This gives a compact conjugation taking $p(D)$ to $p(s_\alpha D)$. The points differ since $\alpha$ changes sign. Applying `bottom_strict_crossing` and `CompactModelFlag.crossing` gives

$$\operatorname{Im}\lambda(s_\alpha D)<\operatorname{Im}\lambda(D)+t.$$

Using the reflection formula and dividing by $t$ proves `transfer_simple_strict`, the strict bound $\langle\lambda,\alpha^\vee\rangle>-1$.

`transfer_dominant` assumes analytic integrality on the model Cartan and nonnegativity for simple compact roots vanishing on $D$. The coroot period from `CompactCartanCorootPeriod` makes the other simple pairings integers, hence nonnegative by the strict bound. Positivity of the root norm and the simple root criterion give dominance on the full compact positive system. This internal argument derives the non-Levi inequalities from the fine label estimate without a regularity assumption on $D$.
