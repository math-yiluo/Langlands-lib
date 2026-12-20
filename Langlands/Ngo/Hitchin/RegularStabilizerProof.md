# Proof of regular evaluation in line frames

`StabilizerEvaluation.regularStabilizer` proves `RegularStabilizerStatement`.

Given a test landing in the open, factor its structure map through the open
immersion. The pullback adjunction `baseChangePointsEquiv` transports
postcomposition with the comparison to postcomposition with the restricted
isomorphism. This gives a bijection over the test. For an element `g` fixing
the field, the universal stabilizer point `stabLift` is determined by `g` and
the field. Taking the unique preimage of this point and applying the pullback
adjunction for the characteristic map proves `isRegularOn_ofSection`.

For `IsRegularOn.twist`, fix a twisted field `x` and an element `g` in its
stabilizer. In each frame after each change of test scheme, the formula
for the inverse image of `twistOpen` puts the chart of `x` in the original
open. The chart formula for the action then gives a unique preimage of the
restriction of `g` under evaluation in this frame.

These preimages are compatible under restriction by naturality and uniqueness.
Under a change of frame, transport by the group dilation gives the new
preimage by compatibility of evaluation with dilation and the same uniqueness.
The resulting `TwistedPoint` gives a map into the twisted total space. Its
projection equals the prescribed parameter since they agree in every frame.
The fibre coordinate formula now shows that its evaluation is `g`, and that
any other solution has the same coordinates, hence is equal to it.
