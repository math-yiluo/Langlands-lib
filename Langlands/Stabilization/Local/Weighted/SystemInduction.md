# The charts for specialization in measured induction

`ScaledInterval.UpperChart` describes the input to the second limit of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, II.1.7, pp. 201–203, for the system variant on p. 212 of II.1.9. The source Levi has index $\top$, the ambient group has index $\bot$, and the inducing Levi has index $m$. The new interval $K$ runs over $r\le m$ in the order of inclusion of split components.

At a source point $p$, assume the transpose of the normalized constant term sends its measured generator to a finite sum $\sum_i z_i d_{q_i}$ of measured generators in the inducing Levi. The normalizations in this equality fix the coefficients $z_i$. `ProjectedRoots` asks that the scaled roots at $q_i$ be the distinct nonzero projections to the intermediate centralizer component $c\supseteq A_m$ and that

$$\rho_i(\alpha)=\sum_{\beta\in T_p,\ \operatorname{pr}_c\beta=\alpha}
\operatorname{pr}_c\rho_p(\beta).$$

This is the projection of II.1.8(9), p. 208, used with II.1.9(3), p. 209. All projections are orthogonal. The parameter maps approach one along a common nontrivial filter. For each nonzero restriction to $A_m$ the two characters must agree along these maps after multiplying by a common positive denominator, as in the rational character convention of II.1.8, pp. 208–209.

There are two sets of parameters at each $q_i$. One belongs to the measured system $K$ and is in general position in the limit. The other belongs to the ordinary chart in `InductionInterval.OrdinaryComparison`. Require the translated ordinary rows at these parameters to agree on each test eventually. The ordinary comparison includes local representation by a test, orbit closure incidence, central translation and the ordinary orbital descent formulas with their measure factors. These are the geometric inputs at pp. 201–202.
