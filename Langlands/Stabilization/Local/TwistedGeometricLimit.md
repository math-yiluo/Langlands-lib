# Perturbation estimates for finite geometric presentations

`TwistedGeometricLimitStatement` combines the passage to geometric
distributions in Mœglin–Waldspurger, vol. 1, II.1.5(1)–(3),
pp. 194–196, with compact subtraction and support in vol. 2,
VIII.1.9(1)–(3), pp. 954–955. It gives a quantitative consequence
of these constructions under the hypotheses of
[TwistedFaceLimit](TwistedFaceLimit.md) and
[TwistedGeometric](TwistedGeometric.md).

Use the neutral centralizer quotient measures of `PointMeasures`,
coherent in the ambient Levi level, the source character and the
square root of the semisimple discriminant in the bottom Levi.
The test carries the ambient Haar line and the geometric input the
dual Levi line. The modified perturbation sums use the ambient
discriminants and split corrections of `FaceSystem`. Assume the
modified distribution laws with the face estimates of II.1.2(3),
pp. 187–189, point convergence, the point recursion laws and the
generation and relation conditions `Presentation`.

Write \(d_a=\sum_p a_p\gamma_p\) for `P.combine a`, where \(\gamma_p\)
is the measured generator. For a fixed level \(g\) and compact orbital
class \(x\), let \(A_p(t_p)\) be the recursive approximation using a
choice of representatives at all levels. Define
\[
 A_a(t)=\sum_p a_p A_p(t_p),\qquad
 E_a(t)=\sum_p |a_p|\sum_k |r_{p,k}(t_{p,k})^{s_{p,k}}|.
\]
For any finite set \(K\) of points, let the perturbations approach the
identity along the prescribed directions at every level for \(p\in K\),
on a common filter. Then for each \(a\) supported in \(K\), \(E_a\)
tends to zero and \(A_a\) tends to the compact row at \(d_a,x\).
Consequently the limit is independent of the presentation and of
the chosen representatives.

There is a positive constant \(c\) such that eventually, simultaneously
for all such \(a\), the error is at most \(cE_a(t)\). Moreover a compact
set \(\Omega\) can be fixed from \(g,x\) before choosing representatives,
\(K\) or perturbations. If \(d_a\) is carried by a set disjoint from
the conjugacy saturation of \(\Omega\), then the same estimate bounds
\(|A_a(t)|\) itself. The coefficients can vary in this estimate.
Convergence to zero with varying coefficients requires control of
the weighted error.
