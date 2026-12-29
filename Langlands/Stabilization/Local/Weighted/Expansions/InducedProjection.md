# Transport of the inducing action in the height coefficient formula

`InducedProjectionStatement` gives the compact-test formula of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, III.2.6(1), pp. 336–338, in terms of equivalences of representation spaces. The comparison of traces when twisting the test is a consequence of the operator relations.

Use the rational untwisting chart, inducing family $P$, weight $B$, Haar measures, torus coordinates, height $x$ and vertical character parametrization $w$ of `WeightedProjectionStatement`. In particular the restrictions of the ambient actions are admissible and a common open subgroup of the centre acts trivially. The height lattice is full.

For every continuous compact character $\chi$, `TwistAxes.Transport` gives a unitary extension $\kappa$, an inducing family on a possibly different space with a weight, and a linear equivalence $e$ for each pair of quotient and vertical parameters. Write $t$ for the lifted quotient parameter, $s=t+\operatorname{vertical}(u)$, and $\xi=\kappa w(u)$. With $p:H\to D$ the quotient map, the two required relations are
$$
\rho'_s(h)e=\xi(p(h))e\rho_t(h),\qquad E'_s e=e E_t,
$$
where $E_t=P.\mathrm{origin}(t)\circ B_t$ and $E'_s$ uses the transported family. Thus the same equivalence identifies the actions after twisting and the inserted operators. Existence of such equivalences is an input about the inducing models.

Assume the transported weighted characters on compact tests vary continuously in $s$. For fixed $f$, `transportTrace` takes their values $J(\chi,s)$ and extends them by zero to discontinuous character indices. Let $J_0$ be the trace of the restricted integrated action on $R(g)=f(i(g)t_0)$ with the insertion $\rho_t(t_0)\circ E_t$ as in `WeightedProjectionStatement`. Then `TwistAxes.Inversion` holds, $J$ has finite support in $\chi$, and
$$
\operatorname{twisted}(x,J_0)=\operatorname{average}(\operatorname{model}(x,J)).
$$
The average includes the reciprocal compact volume and the inverse evaluation of the chosen extension at the twisting point.
