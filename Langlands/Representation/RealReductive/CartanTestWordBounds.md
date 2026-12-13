# Derivative bounds for the Cartan sum of squares

The orthonormal horizontal and compact directions form the basis
`sumOfSquaresBasis` by their direct sum decomposition of the real Lie
algebra. The enveloping algebra acts on the image of the smooth tests in
Haar \(L^2\) by transporting the test function action through
`smoothTestL2Equiv`.

The image of a real Lie bracket is the commutator of the corresponding
derivatives. Expanding that bracket in `sumOfSquaresBasis` expresses the
commutator as a linear combination of the basis derivatives. These
derivatives are skew-symmetric by Haar integration by parts. Applying the
common-domain word bound to this family controls the norm of every word of
length \(m\) by a constant times the \(L^2\) norm of
\((1-Q)^m f\), where \(Q\) is the Cartan sum of squares on tests.
