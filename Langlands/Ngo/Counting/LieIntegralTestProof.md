# Equivariance and descent of the integral Lie test

`Langlands.Ngo.Counting.lieIntegralTest_spec` proves `LieIntegralTestStatement`.

First cancel the generic Lie isomorphism in the equivariance equation `lieGenericIso_act`. Passing through the pullback adjunction takes the pulled-back action to the original action by `pullAction_apply`. Naturality along the isomorphism of the test spectra gives equivariance in model coordinates.

For stability, use `mem_baseChange_coefficientIntegralPoints_iff` to lift the group point to the model over the larger integer ring. Lift the Lie point using the test itself. Acting on these two lifts gives a lift of the required value by naturality and the equivariance just proved.

For rational descent, read a rational Lie point in model coordinates over the ground field. This map is injective. For a section of the integral Lie scheme the adjunction cancels the base change in `liePointMap`, so the model value is exactly the scalar extension of that section. This identifies the original Lie test with membership in the image of change of coefficients. The same model value extends to the value of `fixedSection`, as seen by projecting to the original scheme.

Finally, the public theorem `LieIntegralTest.mem_range_changeRing_iff` states that a point of an affine scheme comes from an injective coefficient homomorphism if and only if every coordinate lies in its image. The reverse implication uses `IntegralModel.affinePointLift`. Apply this criterion on both fields and use `IntegralModel.integerRange_intersection` on each coordinate. The relative vector scheme is affine over the affine base, so the criterion applies.
