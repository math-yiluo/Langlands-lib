# Unit tests under adjoint conjugacy

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2 (`moeglin-waldspurger-2016-twisted-stabilization-2`), VI.1.1,
p. 592, use the characteristic function of a hyperspecial subgroup \(K\)
with Haar measure giving \(K\) mass one in the untwisted case. The
independence in VI.5.2(1), p. 694, concerns families related by adjoint
conjugation. `HyperspecialUnitStatement` isolates the local change of
variables needed to compare the units at a place where the families differ.

Fix a nonarchimedean local field, a connected reductive group \(G\), an
adjoint quotient, and a Haar measure \(dg\) on \(G(F)\) with the rational
point topology and its Borel sets. In fixed measure coordinates the
compact open unit is
\[
u_K = \operatorname{vol}_{dg}(K)^{-1} 1_K.
\]
Assume `Langlands.HarmonicAnalysis.AdjointInnerHaarStatement`. If the
action \(a\) of \(m \in G_{\rm ad}(F)\) takes a subgroup \(K\) onto an open
subgroup \(K'\), the two masses coincide and \(u_{K'}(a x)=u_K(x)\).
The formal formula `normalizedUnit` uses `ENNReal.toReal`. Its value at
infinite mass is zero. Only compact open subgroups are needed for the
unit interpretation.

`OrbitalIntegrals` records the data for evaluating
\[
R(f)=\sum_c b_c\int_{Q_c} f(p_c(q))\,d\nu_c(q).
\]
For ordinary stable orbital integrals the indices are rational classes,
the \(Q_c\) are centralizer quotients, the \(p_c\) are orbit maps, and
the \(b_c\) include the normalization factors. The formula follows the
sum of orbital integrals as in `Langlands.Endoscopy.StableOrbit.Orbital`,
with explicit scalar factors. It uses `finsum`, so it applies to finite
class sets and is zero for a summand of infinite support.

The geometric input `R.Transports a` specifies a permutation of the
classes preserving \(b_c\) and measure-preserving measurable equivalences
of the quotients intertwining \(p_c\) with \(a\). This is a condition on
the orbit charts and measures for a given row. The statement derives
\(R(u_{K'})=R(u_K)\) for every such row. It does not construct those
charts or prove their compatibility for any particular choice of
centralizer measures.
