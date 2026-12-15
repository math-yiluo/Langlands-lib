# Pullback averaging on the rational polarization cone

`virtualPolarize` proves `VirtualPolarizeStatement`. First, a positive
rational scalar preserves rational polarizations. Multiply the old integral
representative by the numerator and its denominator by the denominator of
the scalar. The integral multiple stays polarized by
`DualWitness.isPolarization_of_positive_rational_multiple`. The addition law
in `rationalPolarizationLaws` extends by induction to nonempty finite sums.

Apply `virtualAverage` to
$$
T(x,y)=\rho(y)^\vee\circ\mu\circ\rho(x).
$$
For each basis vector $b_i$, the action $\rho(b_i)$ is invertible by the
division hypothesis. The pullback law in `rationalPolarizationLaws` makes
$T(b_i,b_i)$ a rational polarization. The weighted diagonal sum is a
rational polarization by the two closure properties above.

Right multiplication in the first argument of $T$ precomposes by the
action. In the second it postcomposes by the dual action, by contravariance
of `DualWitness.rationalMap`. Thus the averaging identity gives the desired
adjoints. Any old adjoint pair commuting with the action remains adjoint
term by term because its two members pass through the action and dual
action respectively. Linearity then gives the identity for the sum.
