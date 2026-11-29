# Topology and coordinate tests for tame roots of unity

For any field `F` and any natural number `p`, `TameRoots F p` carries its published
subspace topology from the product of discrete groups `Fˣ`. `TameRoots.unitComponent`
is the evaluation at an index, valued in `Fˣ`. Its value in `F` is the published
`TameRoots.component`.

The topology is Hausdorff and totally disconnected because the coordinate map embeds
the group into the product of discrete spaces. Continuity of maps into `TameRoots`
is equivalent to continuity at every coordinate. Multiplication and inversion are
continuous by this test. For compactness, the allowable values at an index `n` form the
finite subgroup `rootsOfUnity n F`. Their product is compact and the compatibility
conditions along divisibility cut out a closed subset of it, since the two maps in
each condition are continuous into a Hausdorff space. Thus `TameRoots F p` is a
profinite topological group.

`TameRoots.surjective_of_unitComponents` assumes that `p` is prime. In a compact source,
the fibres over the components of a prescribed compatible family are closed. Given a
finite set of indices, their product is positive and still prime to `p`. Matching the
component at that product matches the components at all the original indices by the
power relations. The finite intersection property then gives a point matching every
component and hence the family itself.

The constructions derive from the inverse limit in Laumon (1987), (2.1.1), p. 151,
using discrete finite groups and the product topology. Registered as
`laumon-1987-fourier-weil`, SHA-256
`c666e214ae586651b9f171f6a39d755e58f96379970ffa98bafb2d9be591fc8e`.
