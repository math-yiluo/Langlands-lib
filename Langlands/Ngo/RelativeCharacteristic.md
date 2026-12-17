# The characteristic map in a relative Lie chart

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.3.3, p. 11,
uses the split characteristic map χ and Kostant section ε over the scheme
carrying the outer torsor. The base change step here allows an arbitrary
scheme over the field. It also allows any affine group scheme over the
field for the underlying comparisons.

The isomorphism `splitLieChart` goes from a relative Lie model of the
base changed group to the pullback of the split Lie vector scheme. It
combines two comparisons through a relative Lie model over the field.

* `TwistedGroup.liePullback` identifies the first model with the pullback
  of the intermediate one. Naturality under group automorphisms follows
  by projecting the two infinitesimal points to the original group, where
  the assertion is the first projection formula for a pullback map.
* `affineLieChart` identifies the split vector scheme with the intermediate
  model. On affine tests the differential `Lie.vectorMap` acts on the
  dual-number kernel by postcomposition. Cancelling the isomorphism of
  thickenings therefore proves naturality on the whole vector scheme.

The two comparisons respect the adjoint action. The formula
`splitLieChart_adjoint` uses the pullback adjunction to express this on
an arbitrary test scheme over the new base. Its proof uses the action
law for each comparison and `Lie.pullAction_apply`.

`relativeCharacteristic` composes the chart with the pullback of χ.
`relativeSection` composes the pullback of ε with the inverse chart.
The section identity follows by cancellation. The two naturality lemmas
transport equivariance for a given automorphism and an endomorphism of the
target. Finally, `IsCharacteristicMap.relative_adjoint` proves invariance
under the relative adjoint action for a split pinning and any characteristic
map satisfying `IsCharacteristicMap`. It applies the chart formula and
`IsCharacteristicMap.adjoint_hom` to the adjoint points over the field.
