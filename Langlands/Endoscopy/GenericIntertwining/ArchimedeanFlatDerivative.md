# Infinitesimal translation and flat families

This module studies the infinitesimal action on the smooth induced spaces
of `SmoothInductionFrechet` through the parameter identifications in
`ArchimedeanFlat`. The purpose is to differentiate sections in the group
variable while retaining holomorphic dependence on the parameter.

Let \(D_\nu(X)\) be the derivative of left translation by \(\exp(tX)\)
at \(t=0\). The map `indDerivative` packages this operator as a continuous
linear endomorphism. Linearity follows from uniqueness of derivatives at
each compact evaluation. For unitary inducing representations,
`map_indDerivative` passes a continuous intertwiner through the difference
quotient in the smooth topology.

Fix an exponent \(x\) and write \(T_{x,\nu}\) for flat transport. Then
`indDerivative_flatTransport_compact` gives, for \(k\in K\),
\[
  (D_\nu(X)T_{x,\nu}F)(k)
  = (D_x(X)F)(k)
   + \left.\frac{d}{dt}\right|_{t=0}
     (x-\nu)\big(H_P(\exp(-tX)k)\big)\, F(k).
\]
To obtain the scalar derivative the proof uses smoothness of the
exponential of the height pairing. Conjugating the one-parameter group
through \(k\) reduces this to right differentiation. The pairing vanishes
at \(t=0\), so a local logarithm recovers its differentiability. The
product rule now gives the displayed identity.

In particular `indDerivativeVariation` is linear in the change of
exponent. For an entire parameter map, expanding this linear dependence
in a finite basis proves `FlatCombination.derivative`. Finite sums of
flat sections with entire coefficients remain of this form under each
infinitesimal translation. Thus linear tests giving holomorphic functions
on flat sections also do so on such differentiated families, by
`FlatCombination.differentiableOn`.
