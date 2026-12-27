# Induction of the invariant integral and the power estimate

`InducedDescentLaws` is the passage from translated orbits to induced geometric distributions in Mœglin–Waldspurger, volume 1, II.1.7, pp. 199–203, including (12). Use an `InductionInterval` with finite descent for all its perturbation systems. Assume the parameter comparisons, the descent identities in general position and specialization at the inducing torus as specified in `InducedDescent`.

For the source generator $d_p$, the sum $\Phi(a)$ defined by coefficient descent tends to $I_L^G(c^*d_p,x)$ as $a$ tends to one through the general set in the ambient chart. There exists a single exponent $s>0$ such that, for each $p$ and each ambient test class $x$, some $C>0$ satisfies

$$|I_L^G(c^*d_p,x)-\Phi(a)|\le C\,d_p(a)^s$$

for all sufficiently close general $a$. Here $d_p(a)$ on the right means the scale `g.r p a` of the ambient perturbation system, independent of $x$.

For every $\delta$ in the complex span of the generators, $c^*\delta$ is geometric and the following equality holds on the ambient test quotient,

$$I_L^G(c^*\delta)=\sum_{L'}d_M^G(L,L')\,\mathrm{ct}_{L'}^* I_M^{L'}(\delta).$$

The duals are transposes of the normalized constant terms. For systems presenting the geometric space, the span is the entire geometric subspace. The identification of the two limits here leaves the equisingular input, local test comparison and coefficient specialization explicit.
