# Opposite real angle transforms on a rotation slice

Let \(k(t)\), \(x(t)\), and \(a(t)\) denote the rotation, upper root, and
positive coroot in a real rank-one chart. On the slice \(k(t)g\),
`IsKPRealRotationLocalNormalization` requires holomorphy in
\(\operatorname{Re}u>-1/2\) and the cleared equation

\[
D_{\mathbb R}(1+2u)M_u(k(t)g)
=D_{\mathbb R}(2u)\int_{\mathbb R}
  F_u\bigl(k(\pi/2+\delta)x(y)k(t)g\bigr)\,dy
\qquad (\operatorname{Re}u>1),
\]

where \(D_{\mathbb R}=\Gamma_{\mathbb R}^{-1}\).

The proof of `IsKPRealRotationLocalNormalization.eq_angle` uses the
cotangent integral formula in `KPRealSimpleNormalization` with the rotation
angle shifted by \(\delta\). It assumes the chart, invariance under the
upper root, the specified coroot covariance, and a flat \(C^1\) rotation
amplitude with antiperiod \(2\pi\). Evaluation at a point of the \(4\pi\)
circle commutes with the Banach-valued angle integral. For
\(\operatorname{Re}u>1\), the integrand is continuous up to the endpoints,
which gives the integrability used in this evaluation. Cancelling the
nonzero \(D_{\mathbb R}(1+2u)\) gives equality of the local value and the
angle transform there. The identity theorem extends the equality to
\(\operatorname{Re}u>-1/2\).

`kpRealRotationLocalNormalization_opposite` uses the transform
composition in `KPRealRotationContinuation`. When the inner transform
gives the second \(C^1\) antiperiodic amplitude along the slice, the
amplitudes agree on the circle by surjectivity of the real-angle
parameter. Applying the transform at \((-u,-\pi-\delta)\) in the common
strip and evaluating at zero gives twice the original value at \(g\).
