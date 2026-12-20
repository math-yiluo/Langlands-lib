# Twisted neutralization from the smooth section orbit

`twistedRegularGerbe` proves `TwistedRegularGerbeStatement`. The regular
locus equals the image of the smooth orbit by `twistedRegularOrbit`. To
check invariance at a point, pull the orbit back along a test map and
choose a point above the given one. On this pullback multiply the first
orbit coordinate by the translating group element. This proves membership
for the translate, and the inverse element gives the converse.

The twisted group is reductive by descent, hence affine and smooth. The
characteristic map is invariant and retracts the section, so its composite
with the orbit map is the smooth projection to the parameter. Smoothness
of the restricted characteristic map follows by descent through the
smooth surjective orbit map.

Apply `sectionOrbitGerbe` and `sectionGerbeCoherence` to the lifted section
and lifted orbit on this invariant open. The relative vector scheme is
affine and hence separated over the base, and the open immersion intertwines
the restricted action with the adjoint action. This gives both neutrality
at each parameter and the coherent comparison under restriction.
