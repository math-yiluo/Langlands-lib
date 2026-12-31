# Spectral rows from matching tests on the real components

`CompactTransfer.Real.KSpaceTraceRowsStatement` explains how to pass from identities in the individual components to the trace expansion used for a real K-space in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.3.3–5, pp. 459–464. It uses the normalized orbital equations for the real K-space of I.1.11 and the transfer conventions of I.2.3–8. All maps here use fixed Haar coordinates.

Fix the analytic data `C` of a real K-space, one auxiliary target `Y : RealStable` with affine structure morphism upstairs, and a row system `R` for each component. These rows specify the norm data, rational representatives and factor values. Assume `RegularMatching`.

* The discriminant roots agree as in `KOrbital.Component.SameRoots`, and each smooth compactly supported test has a raw auxiliary match in its component. The auxiliary functions have the inverse central character and compact support downstairs.
* The stable orbital functions of each auxiliary test are continuous on the regular set, and the subset regular for all the components is dense there.

There is a unique continuous linear transfer $L$ from the invariant quotient of the K-space to the stable quotient for $Y$ satisfying the common rows. For any such $L$, if $g_i$ matches $f_i$ in each component, then
$$
 L([(f_i)_i])=\sum_i[g_i].
$$
Here `ComponentMatches` imposes the normalized equations on the component's own regular rows. In particular the result is independent of the chosen matching representatives.

For each source component choose a maximal compact subgroup and a `TraceModel` with common ambient label space $X$. Fix a label $q$ and a complex linear functional $\chi$ on the stable quotient. `MatchedTrace` asks, for each component, for one finite linear combination $F_i$ of twisted trace evaluations at central eigendistributions of type $q$ such that $\chi([g])=F_i(f)$ on every pair of matching tests in that component. The combination may be zero. Then the functional $f\mapsto\chi(L([f]))$ lies in `eigenSpan` at $q$ for the combined transform, whose Levi indices include the component tag. This last implication assumes the individual spectral identities and does not establish them for particular representations.
