# Ordinary invariant integrals and their compact theta expansion

`TwistedInvariantStatement` combines Mœglin–Waldspurger, *Stabilisation
de la formule des traces tordue*, vol. 1, II.1.5–6, pp. 194–198,
and II.1.7(1), p. 198, with vol. 2, VIII.1.5 and VIII.1.9(1)–(3),
pp. 954–955 for the link. The field is nonarchimedean of characteristic
zero. Use the fixed source measures and neutral centralizer measures
of [the geometric construction](TwistedGeometric.md) and the height
from invariant rational characters in each chart.

At the fixed bottom twisted Levi \(M\), the given point data include
convergence of the modified weighted formula. The presentation, measure
and compact map hypotheses are those of `TwistedGeometricStatement`.
`OrdinaryMaps` supplies the ordinary character maps into almost compact
orbital classes. These are inputs from the local weighted character
theory of II.1.6. They vanish off the incidence relation and equal the
inclusion of compact orbital classes on the diagonal. The ordinary
maps satisfy the conjugation formula with the same proper parabolic
terms as the point integrals and the compact maps. On strict inclusions
they commute with the projected height multipliers.

`OrdinaryMaps.lower` removes the diagonal. `IsInvariant` expresses
`Weighted.WeightedRow` for this family and `PointMeasures.weighted`.
There is a unique family of linear maps \(d\mapsto I_M^g(d)\) on
geometric distributions, taking values in the dual of the almost
compact quotient, with finite height dependence for each \(g,d\) and
\[
 I_M^g(d,[f])=J_M^g(d,f)-\sum_{l<g}I_M^l(d,\phi_l^g(f)).
\]
On the left the compact class enters the almost compact space by
`ofCompact`. For every point \(p\), the value on \(\gamma_p\) depends
only on the component at \(H_g(j_g(p))\), also when different points
present the same generator.

Restoring the diagonal gives the first identity below. The second is
the compact link for all geometric inputs and compact classes \(x\).
\[
 \begin{aligned}
 J_M^g(d,f)&=\sum_{l\le g} I_M^l(d,\phi_l^g(f)),\\
 {}^c I_M^g(d,x)&=\sum_{l\le g} I_M^l(d,{}^c\theta_l^g(x)).
 \end{aligned}
\]
Here `compactTheta` constructs each theta row from its ordinary map
and the given compact system. The invariant integrals in both sums
are obtained by the height recursion of `Weighted.HeightRecursion`.
