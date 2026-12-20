# The residual sign of a translated wall coefficient

For a real Cartan root triple, `compactCorootSign` is the square of the
reflection representative, regarded as an element of the ambient maximal
compact subgroup. The result `compactCorootSign_fixes` concerns any
finite-dimensional compatible module. A vector annihilated by the split
coroot is fixed by this square.

The proof uses the quarter turn in `expAd_quarterTurn_apply`. The adjoint
action of the square fixes the rotation generator. As in
`CayleyWallTensorPhase`, exponentiating the Lie action gives an invertible
intertwiner commuting with the square. The quarter turn carries the split
coroot to a nonzero imaginary multiple of the compact direction. The
transformed vector is thus killed by this direction. The compact
exponential formula `compactAction_exp_of_eigen` with eigenvalue zero shows
that its half-period acts trivially. Inverting the intertwiner gives the
claim on the original vector.

When the inverse Cayley Cartan is compact and the parabolic has the given
split part, the split coroot belongs to this part. Thus
`splitWeightFactor_zero_sign` applies the fixed-vector result to the whole
zero split weight factor. Tensoring with that factor and taking a central
block preserves the scalar of the original coefficient by
`HasCompactScalar.translation_of_trivial`.

The other ingredient is the formula for `wallResidualSign` in
`CompactResidualWeight`. Adding a form which vanishes on the compact
coroot generator leaves the residual exponential unchanged. This holds
for `simpleWallShift` by its analytic integrality and zero root pairing.
Combining the two arguments gives `wallCoefficientBlock_sign` for an
admissible upper wall series. For two discrete wall series on the zero
Levi, `isWallCoefficientTranslation_simpleWallShift` then applies
`isWallCoefficientTranslation_of_connected`. It assumes the corresponding
translation equivalence on the connected zero Levi.
