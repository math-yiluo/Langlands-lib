# The Lie orbital collision value as a distribution

For Haar measure \(\mu\) on the product unitary group and an ordered angle
chamber \(w\), `unitaryLieChamberCollisionDistribution μ w` is a continuous
complex-linear functional on smooth compactly supported tests on the ambient
product of matrix spaces. Its value on \(F\) equals
`unitaryLieChamberCollisionValue μ F w`, the limit at zero through \(w\) of
the full collision derivative of the Vandermonde-weighted Lie orbital integral.

At any fixed regular angle, the compact conjugator bound in
`UnitaryLieMatrixOrbitalIntegral` places all group points contributing to the
orbit jet of a test with support in \(K\) in one compact set. Differentiation
under the integral bounds the jet by the Haar mass of this set, a bound on the
norm of the conjugation maps, and the order-\(j\) test seminorm. The product
rule for the Vandermonde gives a bound for the weighted jet using the maximum
of the seminorms through order \(j\). Linearity follows from the linearity of
the weighted orbital germ in the test.

The fixed-support test space is Baire by `baireSpace_compactSmoothTests`.
`continuousLinearMapOfTendsto` makes the pointwise limit from
`UnitaryLieCollisionValues` into a continuous linear map on this space. The
limit agrees on tests belonging to multiple fixed-support spaces because its
value is given by the same chamber limit in each. `TestFunction.limitCLM`
then gives continuity for the test-function topology.
