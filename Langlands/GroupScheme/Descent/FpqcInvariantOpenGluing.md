# Gluing invariant quasi-affine quotients

An invariant quasi-affine open has a cartesian quotient over an affine base by
`InvariantOpenQuotient.ofIsQuasiAffine`. If the scheme upstairs is
quasi-separated, the intersection of two such opens is quasi-compact. Its
inclusion into either open makes it quasi-affine, and the relation preserves
the intersection. For an invariant open `W`, the quotients of the invariant
quasi-affine opens contained in `W` therefore form a diagram indexed by their
inclusions.

The quotient diagram is locally directed. For two chart points with a common
image in a larger chart, lift that image along the larger chart's quotient
projection. Cartesianness of the transition squares places the lift in the
intersection. Its image in the intersection quotient maps to the given chart
points, using injectivity of the open transitions to the larger chart.

The colimit of this diagram is covered by the quotient charts. The original
quotient projections agree on intersections and glue. The inverse image of a
chart under the glued map is its original open. For the reverse inclusion,
express two equal colimit points by a point in a common subchart and use
cartesianness of the transition square. Checking on the quotient open cover
then shows that the entire quotient square is cartesian. Given two test
morphisms to `W` related by a Čech arrow, the inverse images of any invariant
chart along the two morphisms agree. On these inverse images, the chart
quotients identify the two maps. The glued projection thus identifies them
on the test scheme. These properties give `invariantOpenQuotient` for `W` and
`schemeSolution` when `W` is the whole group.

This is the local-to-global step for scheme effectivity from invariant
quasi-affine charts, using the quasi-affine quotient construction from Bosch,
Lütkebohmert and Raynaud, *Néron Models* (1990), §6.1 Theorem 6(b), printed
p. 136, and Mathlib's colimit of a locally directed diagram of open
immersions. The literature ID is `bosch-lutkebohmert-raynaud-1990-neron-models`
and the retained file SHA-256 is
`16d0701b4192ae9db91d083c1df69c0492b00a994aee7bcb0abca365d859d529`.
