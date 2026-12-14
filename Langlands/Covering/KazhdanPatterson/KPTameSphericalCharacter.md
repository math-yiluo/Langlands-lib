# The character of the tame KP spherical corner

`kpTameSphericalFixedLine` treats a positive-rank cover over a nonarchimedean
local field with normalized integral splitting and the indicated KP torus cocycle
for the Hilbert pairing or its inverse. The degree is nonzero in the field and has
absolute value one. For a genuine irreducible admissible representation, the fixed
space of the lifted integral subgroup is a line whenever it is nonzero.

The proof uses `admissibleSchur_centralCharacter` to produce the character of
the centre. Evaluating at a nonzero fixed vector verifies its restriction to
the coefficient group and its triviality on the intersection of the centre
with the lifted integral subgroup. Its pullback along scalar powers is
`kpScalarPowerCharacter`. These characters satisfy the hypotheses of
`kpSphericalPositiveTransfer`, so convolution is commutative at this central
character. The lifted subgroup is open by the local splitting and compact by
continuity of the lift on the compact integral subgroup. The fixed-line criterion
`finrank_fixedVectors_of_sphericalConvolution_comm_of_admissible` now applies.

For any admissible representation with a one-dimensional space of fixed vectors
under a compact open subgroup, `kpSphericalCornerCharacter` evaluates the
distribution character on the test function of a corner element. Each endomorphism
of that line acts by a scalar. The trace formula for the corner in
`Character.distribution_cornerTestFunction_of_finrank_eq_one` identifies the
scalar with this distribution value. This gives `cornerAction_eq_distribution_smul`.
Applying the algebra laws of the corner action to a nonzero vector then proves
that the distribution values define a complex algebra homomorphism. The character
thus supplies local scalars for the discrete trace when the fixed-line hypothesis
is available, in particular on the tame cover above.
