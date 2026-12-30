# Stable sums on compact tests and on auxiliary tests

This is a derived comparison for the real orbital part of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1 (2016), V.2.1 (6),
pp. 496–497. The central average and the restriction to fibres over the
quotient by the derived group come from II.1.10 (4)–(5), pp. 214–215.

For an auxiliary extension $J\to H$ with central torus $C$ and inclusion
$i$, take stable data $S$ upstairs. `auxiliarySource S` uses the same
ambient Haar measure and full stabilizer orbit measures in the source
chart on $J$ with trivial character. Quasi-splitness and the geometrically
inner twist provide the reductivity and outer order conditions.
`AuxiliaryRegularSumsVanish` means that `stableOrbitalIntegral` vanishes
for every regular point and every finite transversal of its geometric class.
Both the compact and auxiliary sums use raw integrals upstairs.

`AuxiliaryStableKernelStatement` assumes the regular orbital theorem
`Transfer.Archimedean.OrbitalStatement`. Let $f$ be a smooth compact test
and $g$ an auxiliary test equal to its central average with weight
$\lambda=S.\chi$ and Haar measure $dc$ on $C(\mathbb R)$. Write
$L_cf(y)=f(i(c)y)$, and let $R_{p,T}$ be the compact sum over the
transversal $T$ at $p$. The auxiliary sum satisfies
$$ R^{\mathrm{aux}}_{p,T}(g)=\int_{C(\mathbb R)}\lambda(c)R_{p,T}(L_cf)\,dc. $$
If $S$ is coherent under central translation and rational conjugation,
vanishing of all compact sums for $f$ therefore implies vanishing of all
auxiliary sums for $g$.

Conversely, suppose the auxiliary sums vanish. Write $N$ for the image of
the derived group on real points. For any compact $K\subset J(\mathbb R)$
there is a compact smooth test $u$ in `regularSumKernel` agreeing with $g$
on $NK$. Every continuous linear form $F$ on compact tests determined by
values on that set satisfies $F(u)=\int\lambda(c) F(L_cf)\,dc$. This
conclusion does not require coherence. It is local on the derived quotient
and makes no assertion that the average of $u$ equals $g$.

Indeed `CentralFibreAverageStatement` gives a single compact realization
proportional to $g$ on each derived fibre. Every geometric class lies in
one such fibre, so proportionality suffices for the converse. Applying the
same construction with $K=\{p\}$ to the continuous compact sum gives the
integral formula. Coherence identifies its translates with sums over the
translated transversals, giving the forward implication.
