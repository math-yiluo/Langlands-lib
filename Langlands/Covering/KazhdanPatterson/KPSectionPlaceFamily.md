# Section families in finite adelic coordinates

`sectionPlaceLinear` and `sectionPlaceCover` express the local tests of
`KPSectionTestFamily` at a finite completion. The ordinary change of variables
uses the general linear group isomorphism induced by the field isomorphism.
The cover first passes from the local factor of the restricted product to
the twisted cocycle and then uses the inverse of the chosen cover isomorphism.
The index `none` selects the spherical test and `some a` selects the regular
cell combination with coefficients `a`.

For a bicontinuous field isomorphism in characteristic zero,
`sectionPlaceLinear_eq` and `sectionPlaceCover_eq` identify the tests with
transported Schwartz–Bruhat functions. The latter identification uses any
local split data for the twisted cocycle. `sectionPlace_levels` transports
the common right invariance neighborhoods of the original families.
`sectionPlace_test` proves local constancy on both sides and the paired
`LocalTest` conditions. To check the inverse character law it uses how the
twisted cocycle isomorphism acts on the central inclusion, followed by the
coefficient and character compatibilities of `KPSectionPlaceEquiv`.
