# The height coefficient on a common inducing model

`WeightedProjectionStatement` is the compact-test calculation of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, III.2.6(1), pp. 336–338. It uses `WeightedPadic.InducedAction` and the cyclic trace convention of `InducedAction.weightedCharacter`.

Take a rational untwisting chart $G\xrightarrow{i}H\xrightarrow{q_H}D$ with base point $t_0$, $d=q_H(t_0)$ and $j(g)=i(g)t_0$. The locally compact groups and Haar measures have the topological and measure assumptions of `CosetIntegralStatement`, with totally disconnected groups and $H$ nonarchimedean. Use the torus coordinates and dual normalization of `DualInversionStatement`, including the compact open subgroup $C$, the probability parametrization $w$ of its annihilator and the vertical phase condition for the chosen height $x$.

Let $P$ be a family of admissible actions $\rho_t$ on one vector space, with admissible restrictions to $G$. Suppose a common open subgroup of the centre of $H$ acts trivially across the family. For any weight $B_t$ put $E_t=P.\mathrm{origin}(t)\circ B_t$. Given a test $f$ on $H$, put $R=f\circ j$ and $W_\xi=(\xi\circ q_H)f$. These are Schwartz–Bruhat tests. At a quotient parameter $a$, write $t=\operatorname{lift}(a)$ and
$$
J_0(a)=\operatorname{tr}\left((\rho_t\circ i)(R\,dg)\circ\rho_t(t_0)\circ E_t\right).
$$
The first conclusion is the absolutely convergent identity
$$
J_0(a)=\int_{\widehat D}\operatorname{tr}(\rho_t(W_\xi\,dh)\circ E_t)\xi(d)^{-1}\,d\nu(\xi).
$$
For the ordinary ambient origin, $E_t=B_t$. The common model expresses restriction of the inducing action and its weight at the operator level.

For the second conclusion take $J(\chi,s)$ with integrable phased integrand on the full torus, extended by zero at discontinuous algebraic characters of $C$. For continuous $\chi$, assume the specified unitary extension $\kappa$ exists and twisting the ambient test by $\kappa w(u)$ gives precisely $J(\chi,t+\operatorname{vertical}(u))$ at $t$. This pointwise condition records compatibility of the intertwining weights with the twists. Then `TwistAxes.Inversion` holds, only finitely many $\chi$ contribute, and
$$
\operatorname{twisted}(x,J_0)=\mu(C)^{-1}\sum_\chi\kappa(d)^{-1}\operatorname{model}(x,J)(\chi).
$$
Here `twisted` and `model` are the quotient and full height coefficients of `TwistAxes`. The statement treats the given inducing model and assumes its pointwise twist compatibility. Constructing compatible normalized intertwining operators is a separate representation-theoretic question.
