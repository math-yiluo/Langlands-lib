# The logarithm in smaller Levi coordinates

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §§4.3–4.4
and §5.4, pp. 152–155, uses Lie representatives in the smaller Levi
to describe the unipotent factors of group elements. `representative`
is the rational vector of a class in that Levi. Its image `leviVector`
in the original Levi uses the corrected twist, while `Attached.vector`
uses the map into the ambient connected centralizer.

Assume `DiagramGeometricExpStatement`. The geometric exponential graph
of the integral row is evaluated on the scalar extension of `leviVector`.
Its rational restriction proves `levi_exponential`. The bound needed
here follows from the ambient bound by `exponentialNaturality` applied
to the closed Levi embedding. The square at the corrected twist gives
`mapped_vector` on Lie algebras. On rational points `mapped_unip` uses
the compatibility of the two Levi charts. Thus naturality gives the
ambient exponential of the image of `Attached.vector`.

`subgroup_log` applies `jordanLogarithm` at the common torsion point.
It provides a logarithm in the connected centralizer whose image in
the ambient Lie algebra exponentiates to the same unipotent factor.
The uniqueness in `localExponential` identifies the images. The
centralizer inclusion is closed, so its differential is injective,
and the two vectors coincide in the centralizer itself. This proves
the logarithm formula for every rational class at the twist.
