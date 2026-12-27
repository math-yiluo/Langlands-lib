# Specialization to the inducing Levi

`InducedLimitLaws` isolates the iterated limit in Mœglin–Waldspurger, volume 1, II.1.7, pp. 201–202, in the proof of the induction lemma on p. 199. It uses the point approximation of II.1.7(2) and the local tests of II.1.7(4). The specialization of the coefficients in (9) is an explicit input here.

Write $M\subset L\subset G$ for the intended Levi configuration. Let $c$ be a linear map of invariant test quotients from $L$ to $M$, used in the application as normalized constant term. Suppose its transpose on $\delta$ is the finite combination $\sum_i z_i d_{q_i}$ of the point distributions of a perturbation system $S$ for $L$ in $G$. Then the transpose belongs to the geometric subspace. Assume finite descent of $S$, as in `UniformEstimate`.

For a compact test $f$ with class $x$, let $\Phi(a)=\sum_R K_R(a)J_R(a)$. The index $R$ runs over the intermediate Levis in the application. Identify it bijectively with the indices at each $q_i$. Let $a$ run in the general set $A$ of a parameter space. The intermediate points $j(b)$ tend to the identity along a nontrivial filter, and $A$ accumulates at $j(b)$ eventually. The parameters $t_i(b)$ in the charts at $q_i$ approach one through their respective general sets. Eventually in $b$, for each $R$, require the following.

* Along $A$ at $j(b)$, $K_R$ tends to the modified coefficient of the corresponding Levi at $q_i,t_i(b)$ for every $i$.
* There is one class $y$ on $L$ such that $J_R(a)=\delta(cy)$ for all sufficiently close general $a$, and each corresponding translated ambient row at $q_i,t_i(b)$ evaluated at $x$ equals $d_{q_i}(y)$. This packages ordinary orbital descent of the local test, with the central translation absorbed into $y$.

Then $\Phi(a)$ tends at $j(b)$ to the sum $\Psi(b)$ of the invariant approximations at $q_i,t_i(b)$ weighted by $z_i$. In turn $\Psi$ tends to $I_L^G(c^*\delta,x)$. Any direct limit of $\Phi$ along $A$ at one equals this same value. The hypotheses concern individual coefficients and ordinary test evaluations. Existence of the direct limit is a separate calculation.
