# Transporting the marked split component

`pointedComponentBaseChange` proves `PointedComponentBaseChangeStatement`.
The comparison starts with `pointedCentralizerComparison`, using the part
which gives a cartesian square for the pointed parameter over the original
regular parameter. Pasting with the square of the geometric point and
factoring through the square of the original point gives `specialize`,
a cartesian comparison over the identity of the common field spectrum.

The coordinate calculations adapt those in `CameralDeltaBaseChangeProof`.
First form the pullback of the toral cover along the characteristic.
Next pull back the scheme of frames. Pasting the two cartesian squares
with the comparison of the families gives a cartesian square of split
covers. Its comparison map projects both the toral and frame coordinates.
To check equivariance one compares the parameter, the toral coordinate
and the frame. The parameter is fixed. The frame is changed by the deck
transformation, and the Weyl action uses the resulting frame. Both the
deck transformation and the section giving the Weyl action commute with
projection, as does the action on the toral scheme.

On the geometric fibres the comparison map is an isomorphism since it is
the pullback of an identity. Use `IsPointedMonodromy.geometric` to choose
a normalization and a marked point on the changed curve. Composing the
normalization map with the isomorphism gives a finite birational map from
the same normal scheme, hence a normalization of the original cover.
`SplitCameralPairProof.transport` applied to the identity of the normal
scheme puts the action over the new projection and preserves both
subgroups at the marked point. The coordinate equations give the projected
mark. Finally `MarkedSplitCameralProof.pointed_value` places the toral
image in the inverse image of the regular open, which gives the required
regularity after projection.
