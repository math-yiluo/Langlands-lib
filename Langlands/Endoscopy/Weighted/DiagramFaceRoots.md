# Coroots and the split centralizer on an elliptic face

Consider a [forward elliptic face](DiagramForwardEllipticLevi.md) of a
full inner comparison. Suppose the root map of the full comparison is
onto. For the Levi take matching tori over the base field and a twist
whose pinned action agrees with the actual star action of the Levi on
restriction from the geometric field. `DiagramForwardEllipticFace.leviRoots`
then supplies the [root comparison](DiagramInnerLeviRoots.md) on the
smaller inner diagram.

## Recovering coroots

Let $e$ be the lattice map for the full comparison. Its image is the
ambient coroot lattice. For a covering root $i$ take any lift $z$ of the
corresponding ambient coroot. Pairing with $z$ takes the value two on
$i$. The reflection that it defines preserves the covering roots. Indeed,
reflect the corresponding roots downstairs and use surjectivity on roots
to lift the result. Evaluation on arbitrary cocharacters verifies the
reflection formula upstairs.

`DiagramLeviRoots.coroot_of_surjective` applies uniqueness of the
reflection functional on the span of a finite set, in the form of
`Module.Dual.eq_of_preReflection_mapsTo'`. Thus $z$ and the coroot of $i$
agree on the covering roots. The difference of their images lies in the
coroot lattice and pairs to zero with every ambient root. It vanishes by
disjointness of the coroot span and the kernel of the root form of the
flipped pairing. This argument does not require a semisimple ambient group.

`small_map` expresses the smaller lattice map as inclusion into the full
cover followed by the inverse Weyl change and $e$. The rule for coroots
under this change and the coroot property of the standard face now give
`small_coroot`.

## A fixed cocharacter suffices

The defining cocharacter of the face becomes central in the Levi and is
fixed by its pinned action. The torus action differs by Weyl elements of
the Levi, which fix this cocharacter as well. The
[matching morphism](DiagramMatchingGalois.md) therefore gives a fixed
ambient cocharacter. For `small_centralizer`, an ambient root vanishing
on every fixed cocharacter in particular vanishes on this one. Lift the
root to the full cover and apply the Weyl change. It belongs to the zero
set defining the face, which gives a preimage in the Levi. In particular,
all symmetric roots lift to the Levi.
