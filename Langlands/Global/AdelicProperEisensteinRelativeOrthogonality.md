# The norm-one pairing at relative imaginary parameters

Module `Langlands.Global.AdelicProperEisensteinRelativeOrthogonality`.
`properEisensteinRelativeOrthogonality` proves
`ProperEisensteinRelativeOrthogonalityStatement`. It uses the finite Levi centre
transfer and Fréchet meromorphic continuation. For a proper standard parabolic,
it pairs the continued Eisenstein series at relative imaginary parameters with a
centre-finite smooth rational test invariant under the ambient positive split centre.
With integrable paired operator translates and a continuous scalar pairing, the
pairing is zero on the actual norm-one quotient.

The relative parameter vanishes on logarithms of points lifted from the ambient
positive split centre. The central covariance formula then gives invariance of
the Eisenstein values under that centre, as required for full ambient adjunction
on the norm-one quotient.

Choose an annihilator ideal of finite codimension for the test. Its inverse image
under formal adjunction is cofinite. In the fixed finite Levi quotient of the
inducing data, the shift of the central generator supplied by
`properParabolicCentreDirection` varies by a nonzero real-linear scalar on the
relative imaginary parameters. Outside finitely many scalar shift values, there
is an element \(z\) of the adjoint ideal whose shifted image in this quotient is
\(1\). Those parameters are dense.

For each such parameter, apply `eisensteinCenterPolynomial` to the chosen \(z\).
The continued series satisfies a finite relation in the powers of \(z\) whose
constant coefficient is nonzero at that parameter. Pair the relation with the
test. Full ambient adjunction sends the terms of positive degree to formal-adjoint
operators killing the test. Integrability justifies integrating the finite sum.
The remaining term is the nonzero constant coefficient times the original
pairing, so the pairing vanishes. Continuity extends vanishing to every relative
imaginary parameter.

This proves the infinitesimal-character argument in Delorme,
*On the spectral theorem of Langlands* (2023), §4, (4.6), at relative imaginary
parameters under the stated analytic hypotheses.
