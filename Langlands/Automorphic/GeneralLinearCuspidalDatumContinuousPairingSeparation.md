# Continuous Levi pairings detected by cuspidal-datum tests

`GeneralLinearCuspidalDatumContinuousPairingSeparationStatement` concerns a
positive-rank general linear group and a block cuspidal datum with trivial
split-centre action. The input is a continuous rationally invariant function
whose block constant term has moderate growth for the standard matrix
representation. Suppose its unfolded pairing with every cuspidal-datum section
times a smooth compactly supported projected height profile is integrable on
the norm-one parabolic fundamental domain and has integral zero there. Then,
at every relative split point and compact point, the constant term pairs to
zero on the norm-one Levi quotient with each pure product of realized block
coefficients.

`generalLinearCuspidalDatumContinuousPairingSeparation` proves this using the
compact Iwasawa pairing formula and separation by height and compact tests.
Block rapid decay gives continuity of the Levi pairing in the ambient point.
For each polynomial angular test, the compact section construction realizes
the required averaged product coefficient with that angular test. On the
relative split slice the section contributes the half-modulus factor, while
its projected height profile becomes the Mellin profile in Euclidean height
coordinates. The norm-one condition removes the Levi half-character from the
normalized compact slice.

The proof transports each integrable product from the fundamental domain to
the rational parabolic quotient. The compact Iwasawa pairing formula then moves
the angular average off the test. The inverse-modulus measure density and the
conjugated half-modulus multiply the continuous Levi pairing by a continuous
nowhere-zero scalar. With the pushforwards of Lebesgue and compact Haar
measures, `generalLinearCuspidalDatumCompactProfileSeparation` gives pointwise
vanishing of this weighted pairing. Cancelling the scalar proves the result.
