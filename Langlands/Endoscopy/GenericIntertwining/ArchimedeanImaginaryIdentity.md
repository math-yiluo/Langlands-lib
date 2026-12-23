# Uniqueness from imaginary twists

On the complex split dual of a parabolic pair, let two scalar functions
be meromorphic with regular domains \(U,V\) containing zero. If the
functions agree on the imaginary twists in \(U\cap V\), they agree
throughout \(U\cap V\). In this statement a parameter is imaginary if its
real part vanishes on every real split direction.

For operator families with matching source and target twists,
`Tested.AgreeOnImaginary A B W` expresses pointwise equality on the
imaginary twists in \(W\). The identity theorem `Tested.eq_of_imaginary`
uses this condition with \(W=U\cap V\).

`ParabolicPair.ComplexDual.eqOn_of_imaginary` derives this form of the
identity principle from `ImaginaryHyperplane.eqOn_zero_of_eqOn_imaginary`
and `IsMeromorphicOn.eqOn_of_eqOn_open`. In coordinates given by a real
basis, a vector with purely imaginary entries defines an imaginary twist
by linearity of its real part. Pull the two functions back to coordinates,
apply the totally real identity theorem to their difference in a common
ball about zero, and continue the resulting equality from the ball.

For smooth induction, `Tested.eqOn_of_imaginary` applies the scalar
result to fixed compact-finite inputs and continuous Hilbert dual tests.
Separation by the dual and injectivity of the smooth embedding give
equality of the output sections in the fixed pictures. The parameter
space may be the split dual of a third parabolic, so this comparison
also applies to families pulled back along a sequence of lifts.
`Tested.eq_of_imaginary` gives operator equality at each common regular
point where both operators are continuous for the smooth topologies and
the inducing representation at the source is unitary. It uses the
density of compact-finite vectors and `eq_of_dense_tests`.

This argument allows a product identity verified on unitary twists to
be used on a common regular domain. It makes no assertion about assigned
operator values outside that domain.
