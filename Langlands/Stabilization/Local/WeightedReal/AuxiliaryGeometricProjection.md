# The natural projection to the real auxiliary quotients

`AuxiliaryGeometricProjectionStatement` describes the maps used to take
natural images in Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1 (2016), V.2.1, pp. 491–492. It adapts II.1.10 (3)–(5),
pp. 213–215, to the smooth real test spaces. It includes the forward
stable inclusion. The existence of stable lifts within the transfer-generated
subspace in V.2.1 (6), pp. 496–497, is a separate assertion.

Let \(p:J\to H\) be the auxiliary extension with central inclusion \(i\).
Use the measures of \(S\) upstairs with trivial orbital character. The two
explicit Endoscopy premises `Transfer.Archimedean.OrbitalStatement` and
`Transfer.Archimedean.CentralAverageStatement` give the regular integral
theory and surjectivity of averaging onto the auxiliary tests. For Haar
measure \(dc\), the convention of II.1.10 (4) is
$$
g(y)=\int S.\chi(c) f(i(c)y)\,dc,\qquad S.\chi=\lambda_\natural.
$$
The auxiliary test transforms by the inverse character and has compact
projected support. Write \(A\) for the compact invariant quotient upstairs
and \(B\) for the auxiliary invariant quotient `ArchIntegrals.upstairs`.
The latter uses individual orbital integrals normalized by the square
root of the absolute value of the moving determinant downstairs.

There is a unique complex linear projection in the following sense. It
sends a continuous geometric distribution \(\delta\) on \(A\) to one on
\(B\), with geometric support measured by inverse images of finitely many
rational twisted orbits downstairs. For any compact test \(u\) agreeing
with an auxiliary test \(g\) on neighborhoods of the points of a finite
union of orbits supporting \(\delta\),
$$
(P\delta)([g])=\delta([u]).
$$
For \(g\) obtained from \(f\) by the displayed average, one also has
$$
(P\delta)([g])=\int S.\chi(c)\,\delta([L_c f])\,dc,
\qquad L_c f(y)=f(i(c)y),
$$
with integrable integrand. Every support condition on a set \(Z\)
upstairs is preserved, in the sense of annihilating tests with topological
support disjoint from \(Z\). With coherent measures, if \(\delta\)
annihilates the compact regular stable sum kernel, then \(P\delta\)
factors uniquely through a continuous form supported on \(Z\) on the
auxiliary stable quotient for every choice of representatives.

The germ construction applies to distributions of arbitrary order.
`CentralFibreAverageStatement` realizes an average by a compact test
agreeing on a neighborhood of the supporting orbits and proportional to
the average on each derived coset. Thus individual orbital vanishing
passes to that representative. Stable sums use the same scalar throughout
a geometric class. The discriminant comparison of
`Transfer.AuxiliaryDiscriminantStatement` and regularity allow the common
normalization factor to be cancelled. These facts explain why the germ
construction gives maps on the two quotients.
