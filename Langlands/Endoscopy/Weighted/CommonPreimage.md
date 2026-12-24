# Identifying the covering Levi at a common twist

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §4.4
and §5.4, pp. 153–155, passes from common representatives to the
simply connected covers of the connected centralizers. The ambient
centralizer may change with the twist. `Attached.coverMapOfMatching`
chooses a `CoverMap` at one such twist from a matching construction,
a position of the model torus in the smaller Levi (`Fits`), and a
geometric identification of the two ambient groups carrying one
large Levi inclusion to the other (`LeviPreimage.Aligned`).

The argument for `exists_coverMap` uses `exists_face` and
`centralizerCover` to get the inverse image on the centralizer side.
The composite of the inclusion into the parabolic with the parabolic
inclusion is precisely `small`, so this gives a `LeviPreimage` square
over the smaller Levi. On the diagram side, the restricted shift gives
a second inverse image square inside the given large square. Composing
them by `LeviPreimage.restrict` puts the two sides over the same group.
The geometric identification restricts along the inclusion of this
group. Connected reductivity of the upper face follows by descent from
its pinning. Hence `LeviPreimage.compareGeometric` gives a rational
isomorphism commuting with the two projections.

`exists_coverMap_of_matching` extracts the derived cover and the large
inverse image square directly from `DiagramLeviPosition` and
`DiagramMatchingConstruction`. The choice of a cover and a face in
`coverMapOfMatching` is noncomputable. The uniqueness in the comparison
applies to the isomorphism for fixed squares.
