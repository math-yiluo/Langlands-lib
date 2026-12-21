# Smooth tests and the auxiliary central character

`ArchAuxiliaryStatement` compares the local support and central character conventions on real and complex points, using the smooth space `Endoscopy.Transfer.Archimedean.auxiliaryTests`. Arthur, *The endoscopic classification of representations*, §3.1, p. 123, imposes $f(xz)=f(x)\chi(z)^{-1}$ and compact support modulo the central subgroup in the adelic Hecke algebra. His auxiliary group and embedding are fixed in §3.2, pp. 131–133. On a single auxiliary extension $C\to J\xrightarrow{\pi}H$ the local smooth conditions of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, I.2.4, p. 34, use $f(cy)=\lambda(c)^{-1}f(y)$ and support compact modulo $C(F)$. The statement identifies the right and left conditions for $\chi=\lambda$. It proves that a compact bound for $\pi(\{f\ne0\})$ is equivalent to a compact set upstairs meeting every central orbit on which $f$ is nonzero. Smoothness is over the reals. The comparison concerns local smooth functions and imposes no additional finiteness under a maximal compact subgroup.

For two extensions, identify the bases by a homeomorphism $a$ and write $w(p,q)$ for the auxiliary multiplier on pairs with $a(\pi_1 p)=\pi_2 q$. The two transformation laws for $w$ are the restrictions of the character in I.2.5, pp. 37–38, to the two kernels. `HasSmoothAuxiliaryLifts` makes the local regularity input explicit. Near each $q$ one can choose a lift $s(y)$ into the first extension such that both $s$ and $y\mapsto w(s(y),y)$ are smooth at $q$. The reverse condition uses $a^{-1}$ and the reciprocal multiplier. These are local hypotheses on the charts and multiplier. No choice of global smooth section is needed.

The formula on p. 38 gives the unique complex linear equivalence $e$ satisfying
$$
(ef)(q)=w(p,q)f(p)
$$
for every such pair. The corresponding identification of algebraic duals is uniquely specified by $(d\delta)(ef)=\delta(f)$. This last assertion concerns the full dual of the smooth test space. It does not give a topology on distributions or assert the existence of the auxiliary multiplier.
