# Affine jumps at the Chevalley point of a simple-root fiber

Kaletha and Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
Construction 6.1.17 and Fact 6.5.1, pp. 205–206 and 230, compute affine
root levels in a quasi-split apartment using root fields. In a multipliable
simple direction, the pinning from a generic cocharacter gives a unitary
chart over the field of a root in the fiber and the field of its sum with
its partner.

`RootUnitaryCoordinatesOn.congrInclusion` transports a unitary chart along
an equality of split-torus inclusions. The fields remain the two fields
of the chart, and `coe_congrInclusion_equiv` identifies the images of their
unitary parameters as group points.

`SimpleRootFiber.unitaryChevalleyFiberJumps` computes the jumps at the
descended Chevalley point of the fiber pinning. It assumes
`SplitRelativeRootGroupProductStatement` for the split root-group
product and `AdjacentSimpleRootSpecialLinearStatement` for the adjacent
simple-root \(\mathrm{SL}_3\) homomorphisms. These give the unitary
chart and its Weyl point. The proof uses the split
fixed-point equality for the unitary Weyl image to identify the relative
depths with the prolonged unitary depths. It transports the chart to the
building's inclusion of the split torus and applies the root-field
coordinate jump formulas. Subtracting half the trace-one correction
of Construction 6.1.18, p. 206, gives the extended and ordinary levels
in the simple direction.
Subtracting the full correction gives the ordinary levels in the
doubled direction.
