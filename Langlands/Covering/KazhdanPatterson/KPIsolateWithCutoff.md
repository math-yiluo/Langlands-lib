# Isolating a rational orbit with a prescribed class of finite tests

`KPAdmitsEllipticCutoffs` asks that a condition on the test at a finite place
allow detection of every regular elliptic orbit in any neighborhood of its
representative. Detection means nonzero orbital integral for all compatible
measures, with the topological support contained in the neighborhood.

`KPIsolateWithCutoffStatement` refines finite orbit isolation for the general
linear group over a number field. It keeps the prescribed archimedean kernel
and all finite factors away from the chosen place. The new factor satisfies
the condition, detects the selected rational element locally and is supported
in the prescribed regular elliptic neighborhood. Any rational class detected
by the positive average of the resulting tensor is the selected class.

`kpIsolateWithCutoff` first uses a characteristic function to obtain compact
control of the averaged support. Ordinary orbit isolation gives a smaller
neighborhood. Install the prescribed cutoff there. Nonvanishing of the tensor
implies membership in the earlier support and forces the local coordinate
into the smaller neighborhood. The averaged support lemma keeps those finite
coordinates, so the isolation criterion applies.

`kpPowerCutoffs` verifies this hypothesis for `KPPowerCutoff`, the pullback
of a translated compact character power along a bicontinuous field isomorphism
to another characteristic zero local field. Regular ellipticity descends along
the inverse field map. Apply `kpEllipticTraceTest` in the new coordinates and
push forward the original three measures along the group, centralizer and
quotient equivalences. Compatibility is preserved and the orbital integral
of the pullback is the strictly positive integral in the new coordinates.
