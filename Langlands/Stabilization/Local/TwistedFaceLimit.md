# A quantitative limit for compact recursion

Mœglin–Waldspurger, vol. 1, II.1.5(1)–(3), pp. 194–196, use a
modified perturbation sum and its limit. The estimates on the faces
are of the type in II.1.2(3), pp. 187–189. Vol. 2, VIII.1.9(1)–(3),
pp. 954–955, applies compact subtraction to the limiting distribution.
This module derives an estimate for performing the subtraction before
passing to the limit.

Fix a point \(p\) in the twisted Levi. At each ambient level \(g\)
use the Jordan data, neutral centralizer quotient measure, source
character and ambient Haar measure of `PointPerturbation`. The test
carries the ambient Haar line and the geometric input the dual Levi
line. `FaceSystem.term` is the `Weighted.modifiedSum` with `splitAt`.
It uses the perturbed semisimple discriminants and the corrected
weights of [ModifiedDistributionStatement](Weighted/ModifiedDistributionStatement.md).
`FaceControl` records the root, measure, height, integrability and
positive power estimates required by `Weighted.ModifiedDistributionLaws`
at this split correction. In particular the majorant on each face at
level \(g\) is a constant times \(r_g(t)^{s_g}\) with \(s_g>0\).

`TwistedFaceLimitStatement` first obtains the convergence data needed
by `PointFamily`. Assume the conjugation, density and height laws of
[TwistedRecursion](TwistedRecursion.md). Fix arbitrary representatives
\(u_g\) of compact orbital classes, with no linearity assumption.
Write \(W_g\) for the modified perturbation sum. Define
\[
  A_g(t,x)=W_g(t_g,u_g x)-
   \sum_{l<g}A_l(t,{}^c\phi_l^g(u_g x)).
\]
All incoming compact maps act on tests. For a common filter and
perturbations \(t_g\) tending to the identity off the respective root
walls, the error function
\[
  E(t)=\sum_g |r_g(t_g)^{s_g}|
\]
tends to zero. For every \(g,x\) the difference between the measured
compact row and \(A_g(t,x)\) is eventually bounded in norm by \(cE(t)\)
for some \(c>0\). The approximations converge to the same compact row
for every choice of representatives. At finite perturbation the
approximations may depend on those choices.
