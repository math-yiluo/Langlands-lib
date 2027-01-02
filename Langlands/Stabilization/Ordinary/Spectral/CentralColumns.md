# Ordinary columns after integration over central shifts

Arthur, *A stable trace formula I*, §3, pp. 38–39, gives the ordinary character setting. The comparison concerns the compound expansion of §6, pp. 88–89, formula (6.6) on p. 89,
\[
 I_M^{\mathcal E}(\phi',f)=\sum_{\pi\in\Pi(M_V^Z,\zeta_V)}
   \Delta_M(\phi',\pi) I_M^{\mathcal E}(\pi,f).
\]
`identify_split` is a sufficient condition for identifying the coefficient row in `FibreInversion`. The height cuts, support conditions and comparison on central shifts are hypotheses. This does not prove the compound expansion.

Use `CentralHeights.Stages` at the inducing Levi. The outer base parametrizes joint heights modulo the closure of the central shifts. The inner base parametrizes shifts within an outer fibre. Their measures are \(d\nu\) and \(d\lambda\), with representatives \(s(x)\) and \(r(y)\) respectively. For each projected kernel test \(t\), `SplitColumn` requires that for almost every \(x\) there be a left compact-finite lift \(f\) of \(t\) and a function \(z\) such that
\[
 C_a(t,x)=\int z(y)\,d\lambda(y),\qquad
 z(y)=\sum_{\pi\in\operatorname{supp}d} d(\pi) T_{\pi,f}(s(x)r(y))
 \quad\text{for almost every }y.
\]
Here \(C_a\) is the column on the inducing tensor at the prescribed cut, and \(T\) is the original joint `fibreTrace`. The lift and inner exceptional set can depend on the test and on \(x\).

`finite_outer` uses finiteness of each local factor and preservation under the two convolutions to show that the full convolution \(t_0\) before central projection is itself an eligible lift. The inner identity implies integrability of \(z\) by `Stages.represent` and finite summation. Integrate the finite sum and use `Stages.profile_eq` to replace each resulting profile by the profile of \(t_0\) at this very representative. This proves `profile_column` without selecting the varying lifts measurably.

`integrated_of_split` now integrates these fixed profiles over \(d\nu\). `Stages.integral` and `LevelKernel.projected` give the ordinary trace of \(t\) for each representation, so the column has integral \(\sum_\pi d(\pi)\operatorname{tr}\pi(t)\). With the outer family and local support hypotheses, `HeightCuts.identify` then gives the equality between the branch coefficient and the assembled finite sum, requiring comparisons only for labels with nonzero product entry.
