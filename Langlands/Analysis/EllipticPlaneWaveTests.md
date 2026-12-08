# Iterated oscillatory tests for an elliptic operator

`fixedSupportPlaneWaveTest` multiplies a complex test by a plane wave,
keeping its fixed compact support bound. For a coordinate operator
with globally smooth coefficients, the leading plane-wave symbol
has a smooth reciprocal on unit covectors over every compact set
where the operator is elliptic. The proof extends the reciprocal
from its open domain by multiplying by a smooth cutoff equal to
one on the compact set of spatial points and unit covectors.

`CoordinateScalarOperator.planeWaveRemainderAmplitude` starts with
a given amplitude and repeatedly applies the first-scale remainder
to the amplitude multiplied by a chosen symbol reciprocal. Each
amplitude in this sequence has the original support bound and
depends smoothly on covector, scale, and spatial point when the
coefficients, reciprocal, and original amplitude are smooth.

Let \(K\) be compact in the open test domain of a distribution \(T\)
that annihilates the coordinate operator on tests supported in
\(K\). Fix a real covector \(\xi\) and a nonzero real scale
\(\varepsilon\), and set \(W(x)=\exp(i\xi(x)/\varepsilon)\).
Assume the smooth multiplier \(a(\xi,x)\) is reciprocal to
\(i^r\sigma_D(x,\xi)\) for \(x\) in \(K\). For the initial test
\(b_0=u\) and remainder amplitudes \(b_n\), the identity is
\(T(Wu)=(-\varepsilon)^nT(Wb_n)\). The scaled action on
\(W a(\xi,\cdot)b_n\) is \(Wb_n+\varepsilon Wb_{n+1}\).
