# The trace Casimir on the bottom compact highest weight tensor

`RealReductiveGroup.traceCasimirNoncompactAction` is the difference of the
full and compact trace Casimir actions. In an adapted orthonormal basis it
is twice the sum of squares in the noncompact directions.

`RealReductiveGroup.lift_traceCasimir_apply_of_bottomTensorHighestWeight`
computes the full trace Casimir action on a nonzero vector of bottom
compact highest weight \(\nu_0+\eta_0\). Here \(\nu_0\) is the lowest
compact highest weight of the first factor, and \(\eta_0\) is the bottom
weight of the second factor. Write \(a\) for the full Casimir scalar on
the first factor, \(b\) for the noncompact Casimir scalar on the bottom
line of the second factor, and \(c(\mu)=\langle\mu+2\rho_K,\mu\rangle\)
for the compact highest weight Casimir scalar. Under the weight and
involution hypotheses, the full Casimir scalar on the vector is
\(c(\nu_0+\eta_0)+a-c(\nu_0)+b\).

The proof uses the injective bottom coefficient to read the first
factor's compact Casimir and the second factor's involution scalar.
The involution forces the mixed term to vanish on the bottom compact
highest weight line. The remaining terms give the claimed scalar
after applying the bottom coefficient.

This is the algebraic computation of the compact and noncompact
contributions in Knapp, *Representation Theory of Semisimple Groups*
(1986), equation (12.62), p. 464.
