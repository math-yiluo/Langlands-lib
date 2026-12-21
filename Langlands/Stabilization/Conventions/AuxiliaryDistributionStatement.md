# Stable forms under a change of auxiliary data

Arthur, *The endoscopic classification of representations*, §3.2, printed pp. 131–133, fixes auxiliary data for an endoscopic group. Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.2.5, pp. 35–39, compare choices on the fibre product. On p. 38 the multiplier $\widetilde\lambda_{12}$ carries the first test to the second by
$$f_2(q)=\widetilde\lambda_{12}(p,q) f_1(p)$$
for lifts of the same point. It transforms by $\lambda_1$ in the first central variable and $\lambda_2^{-1}$ in the second. Thus the first factor cancels the inverse character of $f_1$ and the second gives the prescribed equivariance of $f_2$. The same page gives the isomorphism on stable quotients. The dual formula below follows by transporting linear forms along the inverse isomorphism.

`AuxiliaryDistributionStatement` uses the `Transition` of `Langlands.Endoscopy.SimultaneousTransfer` over a nonarchimedean local field of characteristic zero. Its two bases are affine of finite type and identified by `ChartIso`. The affine auxiliary groups are locally of finite type. The transition is aligned with the chart, including the measures, discriminants and compatibility with conjugation. Assume coherence on the target, convergence on both sides and local constancy of the strongly regular stable orbital integrals of each test on each side.

The test map `L.testEquiv` has the displayed formula with `L.weight` for $\widetilde\lambda_{12}$. For $Q_i$ the test spaces modulo the simultaneous kernels of their stable orbital integrals, there is a unique isomorphism $b:Q_1\to Q_2$ inducing this change on classes and satisfying
$$S_q(bx)=\widetilde\lambda_{12}(p,q) S_p(x)$$
for paired strongly regular points, with strongly regular projection to the base. The induced linear isomorphism $d:Q_1^*\to Q_2^*$ is uniquely determined by $(d\delta)(bx)=\delta(x)$. In particular,
$$d(S_p)=\widetilde\lambda_{12}(p,q)^{-1} S_q.$$
The forms here are the algebraic duals of the stable quotients for fixed Haar measures. The result takes the transition as input. It does not construct a multiplier from a pair of absolute transfer factors.
