# Mellin continuation in the real cotangent coordinate

`HasCotangentAmplitude` describes a kernel \(f\) whose value at \(x=\cot\theta\) is
\((\sin\theta)^{u+1} F(\theta)\) for \(0<\theta<\pi\). The cotangent bijection onto the
real line has absolute Jacobian \(\sin^{-2}\theta\). The change of variables identifies
the total integral of \(f\) with the angle integral of \((\sin\theta)^{u-1}F(\theta)\).

If \(F\) is continuous and \(\operatorname{Re}u>0\), compactness gives a bound for \(F\)
on \([0,\pi]\). The integrable zeroth Fourier mode bounds the weighted angle amplitude
and hence gives integrability of \(f\).

For a complete value space and a \(C^{n+1}\) amplitude, `angleNumerator` from
`SmoothRealAngleContinuation` agrees in this half-plane with the root integral multiplied
by \(\prod_{j=0}^n(u+j)\).
