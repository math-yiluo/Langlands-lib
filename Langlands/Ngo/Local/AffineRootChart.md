# Affine tests after a choice of frame

The root group chart can be applied to all affine tests over a given affine
parameter. `AffineChart.pointIso` identifies the point functor of the
pulled back group with `parameterTest` followed by the split `rootFunctor`.
The parameter may in particular be the disc used in Ngô §3.11. The
hypothesis on the ring map says that its spectrum is the given parameter
expressed in the chosen frame.

For an algebra over the parameter ring the test is its spectrum, viewed
over the original base. The pulled back section gives the frame on this
test. Naturality of the frame coordinates makes the comparison of global
functions on the spectrum with the algebra linear over the invariant ring.
`testIso_natural` proves that the resulting algebra isomorphisms are natural.
`inChart` first applies the pullback adjunction and then the root chart.
Their naturality and that of the algebra isomorphisms give the isomorphism
of group-valued functors.
