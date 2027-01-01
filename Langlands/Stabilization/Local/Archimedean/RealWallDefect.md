# Applying the wall relations to the real local defect

`RealWallDefectStatement` connects the chart results for Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, IX.4.1–5,
pp. 1025–1062, with the local construction of IX.8.2, pp. 1112–1116,
in particular (9). It uses the functions of `RealKData.Torus` on each
component. The ordinary function evaluates the ordinary invariant integral
on the transferred distribution. The endoscopic function is the sum of
the invariant terms on the given family of endoscopic distributions.
Their difference is taken in the order endoscopic minus ordinary.

`Arrangement.WallData` imposes the following conditions at each simple
real wall and for every test class in `C.Q`.

* Arthur's boundary and normalization data of `RealOrdinaryJump` apply to
  the ordinary function. The K-space diagrams, stable recursion, transfer
  and regularity data of `RealEndoscopicJump` apply to the endoscopic sum.
* The two modifications are smooth on a common open set containing the
  punctured split ray near zero. The larger Levi functions agree there
  and on an open set containing the positive compact ray near zero. This
  uses induction at the larger Levi as in IX.8.2.

Given the IX.4 chart theorems and the jump cancellation theorem, these
inputs imply `Arrangement.Jumps` and matching one-sided derivatives of the
difference for **all** constant-coefficient symbols at the specified walls.

The remaining conclusions use `RealEpsilonCenterStatement`,
`DefectDerivativeBoundStatement` and `RealLocalDefectStatement`.
`Arrangement.ChartInputs` retains the differential equations, growth,
off-wall extension and patching criterion of `Arrangement.Inputs` and uses
`WallData` for the wall step. This gives signed extension at the origin.
`Atlas.ChartInputs` makes the same substitution on elliptic tori and keeps
coverage, reconstruction, covariance and nonelliptic descent. Such atlases
at all the indicated semisimple points give `LocalRepresentatives` on the
regular orbital generators. The result assumes the existence of these
charts and the stated geometric and analytic properties.
