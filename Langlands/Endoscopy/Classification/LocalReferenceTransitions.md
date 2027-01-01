# Point actions from ordinary transfer transitions

The ordered test argument for AGIKMS §1.6 (pp. 21–22) and §5.4
(pp. 102–103) uses the action on stable classes. This internal
construction relates it to the actual transitions of a local transfer
diagram in the case of trivial transition weights.

Given an ordinary datum and a homeomorphism from its rational points,
`AtCoordinate.connectedClass` pulls the connected test back, passes
to the ordinary test and transports it into the chosen coordinate
before taking its stable class. For a member of the specified symmetry
family, `motion` expresses the inverse base map in these coordinates.
`UnitWeights` requires weight one along the graph of the base map.
In `transition_test`, the ordinary projection identifies a point with
its projection. The formula `Transition.tests_apply` on the graph then
reduces to pullback by this motion.

`AtCoordinate.representatives` transports the top group across the
identification of tests and selects a symmetry for each quotient
automorphism. The selection is injective since the selected symmetry
recovers the automorphism. `Symmetry.onTests` and `transition_test`
prove the action formula. Conversely `realizes_motion` provides an
automorphism for every member, including members outside this selection.

`actionOfProjection` uses a given finite top projection. `testAction`
deduces it from finite membership, local projection and restriction
symmetry. For a geometric transfer diagram `geometricAction` transports
the top symmetry family along the stable space identification and uses
`GeometricTransfer.localProjection` with the semisimple descent and
local row comparison inputs. The unit weights, finiteness and restriction
symmetry for this construction are additional hypotheses.
