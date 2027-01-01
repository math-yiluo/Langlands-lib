# Integral transfer for the ordinary comparison

`Langlands.Ngo.OrdinaryIntegralTransferStatement` concerns an ordinary pair
with its integral endoscopic parameter, regular semisimple generic image
and two normalized Kostant evaluations. There is cameral transfer between
these evaluations, in the sense of `Cameral.MatchesTransfer`. For every
generic torus isomorphism matching in the
common frames, and given affineness and smoothness of the two centralizers,
its specialization at the integral parameter defines a morphism of the
full section models extending that isomorphism. For any two integral models
included as relative identity components with the given generic
identifications, there is also a morphism extending the same isomorphism
between these components. The square with their inclusions commutes.
The equality of the full model map with `Loop.parameterMap` is written
using `HEq` because its source and target are expressed once as integral
model projections and once as pullbacks of centralizers.

This is the compatibility of the regular centralizer map in Ngô §2.5 with
the torus and integral subgroup coordinates used in §8.5.8, printed p. 159.
It is an internal step towards the comparison of neutral integral subgroups.
Invertibility on the neutral components at resultant order zero requires a
further argument.
