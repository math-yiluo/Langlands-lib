# Integration and the enveloping algebra actions

For a real tangent direction \(X\), consider the one-parameter subgroup with initial velocity \(X\). Left Haar invariance writes the orbit of \(\pi(f)v\) along this subgroup as the integral of the left translates of \(f\) times \(\pi(x)v\). The derivative of the translated test is the translate of `leftRegularDirectionalValue`. On a compact time interval these derivatives are supported in a common compact set. Their norms are bounded there by continuity of the derivative of the test and unitarity of the representation. Differentiating the integral at zero gives `integratedAction_leftRegularTestDerivative`.

The identity extends from real tangent directions to the complex enveloping algebra by its scalar, sum and product laws. The resulting `smoothIntegratedAction_enveloping_apply` identifies integration as an intertwining operation on each smooth test evaluated at a fixed Hilbert vector.

An adjoint-invariant enveloping element acts by a scalar on the smooth vectors of an irreducible unitary representation. The intertwining identity gives the same scalar factor on the integrated operator for the differentiated test. If every integrated test is trace class, taking operator traces proves `IntegratedCharacterEigenStatement`.
