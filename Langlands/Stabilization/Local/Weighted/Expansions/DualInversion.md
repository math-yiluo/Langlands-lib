# The inner dual integral in the height formula

`DualInversionStatement` derives the inversion input of `TwistIntegralStatement` from the pointwise twist relation and compact level covariance of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, III.2.6, pp. 336–338.

Use `TwistAxes` with $D$ a second countable totally disconnected locally compact Hausdorff abelian group and $C\subset D$ compact open. Take dual Haar measures $\mu,\nu$ and set the compact volume parameter equal to $\mu(C)$. Suppose $w:U\to C^\perp$ parametrizes the entire annihilator measurably and carries the given probability to its normalized Haar restriction. The vertical phase is $w(u)(d)^{-1}$, also equal to the negative height phase at the vertical parameter for the chosen $x$.

The input $F(q,\xi)$ describes twisting the ambient test by the dual variable at a fixed quotient parameter $q$. It is continuous in $\xi$. The input $J(\chi,t)$ describes the ambient spectral value for the representation twisted by the chosen extension of $\chi$. Its phased integrand is integrable on the full torus. Assume a common open subgroup $K\subset C$ of $D$ satisfies $\chi(z)J(\chi,t)=J(\chi,t)$ for $z\in K$, for all algebraic characters $\chi$ indexed by `TwistAxes`. For each continuous $\chi$ suppose its specified extension is a unitary continuous character $\kappa$ of $D$ with
$$
F(q,\kappa w(u))=J(\chi,\operatorname{lift}(q)+\operatorname{vertical}(u)).
$$
This is where compatibility of the inducing and intertwining operators with twisting enters as a hypothesis.

The integral $W(q)=\int F(q,\xi)\xi(d)^{-1}\,d\nu(\xi)$ is absolutely convergent. `TwistAxes.Inversion` holds for $x,W,J$. In particular,
$$
W(q)=\mu(C)^{-1}\sum_\chi\kappa(d)^{-1}
\int_U w(u)(d)^{-1}J(\chi,\operatorname{lift}(q)+\operatorname{vertical}(u))\,du,
$$
where only characters factoring through $C/K$ contribute. The interpretation of $W$ as the twisted weighted character requires the separate restriction identity on the inducing model.
