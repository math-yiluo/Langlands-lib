# Levi coordinates for the two limits in induction

`InductionInterval` sets up the proof of the induction lemma in Mœglin–Waldspurger, volume 1, II.1.7, pp. 199–203. In the order by inclusion of split components, $\top$ denotes the source $M$, $\bot$ the ambient group $G$, and $m$ denotes $L$. `GermLeviInterval` supplies the injective system of subspaces preserving intersections. Only `coeff false`, the ordinary determinant coefficient $d$, is used, so the auxiliary center group is trivial. The data specify a finite interval for the calculation. They do not classify the Levi spaces of a group.

The spaces $Y_l$ have lower charts from $M$ and upper charts into $G$ whose space maps compose to the fixed inclusion. The maps `ct l` from $G$ to $Y_l$ and `c` from $L$ to $M$ are represented on compact tests by normalized parabolic integration (`NormalizedTerm`). The first is the identity at $\bot$. `G l` denotes the perturbation system from $M$ to $Y_l$ and `S` the one from $L$ to $G$. The former systems use the same source distributions. At each source point $p$, the indices $k\ge l$ are identified with the larger Levis in the chart of `G l`. `Param` is the parameter space of the ambient chart, and `param` gives the changes to the other charts.

For an ambient test class $x$ and parameter $a$ write $J_{lk}(a)$ for `level`. For $l\le k$ this evaluates the ambient row indexed by $k$ in the system `G l` on the translated input and the constant term of $x$. Else it is zero. `rootCoeff` is $v_k(a)=r_M^{Y_k}(p,a)$ in the ambient chart. Define `outerCoeff` by the coefficient descent expression on p. 199 and `phi` by the perturbation sum of pp. 199 and 203,

$$K_r(a)=\sum_k d_M^{Y_r}(L,Y_k)v_k(a),\qquad
\Phi(a)=\sum_{r\le m} K_r(a)J_{\bot r}(a).$$

Three conditions separate the inputs to the summation argument.

* `Compatible` requires convergence of the parameter maps along the general sets, a point-dependent upper comparison of scales, and agreement with $v_k$ on incident indices.
* `GeneralDescent` is the equisingular formula used on p. 200 at the translated points. Whenever $d_M^{Y_r}(L,Y_k)\ne0$, require $J_{\bot r}(a)=\sum_l d_{Y_k}^G(Y_r,Y_l)J_{lk}(a)$ for sufficiently close general $a$.
* `Specializes` includes the finite expansion of the transpose of `c` on the source generator in point distributions of `S`. It gives general parameters $b$ in the inducing charts tending to one with points $j(b)$ approached by the ambient general set. It assumes the individual limits (9) of $K_r$ and the common ordinary test identities of pp. 201–202. At each such $b,r$ the ambient row near $j(b)$ evaluates the source distribution on `c` of a class $y$ on $L$. Each translated row in the expansion evaluates its corresponding point distribution on the same $y$. The central translation is absorbed into $y$. Its choice may depend on $x,b,r$.
