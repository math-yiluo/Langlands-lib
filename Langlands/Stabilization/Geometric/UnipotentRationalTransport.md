# Transport of the rational labels at the identity

Arthur, *A stable trace formula I*, §7 (7.3)–(7.4) and §10,
pp. 139–140, uses the ordinary elliptic indices and their stable
counterparts. In the comparison under a change of central extension
as in *A stable trace formula II*, §2, the ordinary labels at the
identity admit the following criterion.

`pureClass` is the orbital class of a rational unipotent at a level
containing the archimedean places. The construction uses boundedness
of unipotents outside the level. The central unit calculation and the
split component criterion give ellipticity at the identity. Conversely,
Jordan localization and `DistributionBasis.exists_rational_unipotent`
exhibit a pure representative for each globally elliptic class on this
part. Membership of its diagonal tuple identifies the whole orbit.

Let the projection go from the second group to the first, and the
basis transport from the first to the second. `BasisTransport.PureKernels`
requires that for each rational unipotent of the second group, vanishing
of the orbital evaluation at its projection imply vanishing at the
original point on the transported test. This condition allows a change
of orbital measure by a nonzero scalar.

The key argument pulls both labels to the first basis. If the parts
differ, subtracting the test supplied by local variation on the first
part kills the first evaluation while preserving a nonzero second one.
On one part, subtract a multiple of a test normalized to have first
evaluation one. The kernel condition then expresses one vector as a
multiple of the other. Applying the basis coordinate of the second
vector forces equality of the indices.

`PureKernels.orbital` applies this argument using admissibility at the
identity and Weyl constancy. A single pure orbit shows that the image
part is the identity part. Rational unipotent lifting gives the forward
direction of `PureKernels.rationalClasses`, and projection gives the
reverse direction. For an `EllipticTransport` in a resolved system,
`identityFibre` now applies `stableFibre` to give an equivalence of the
stable elliptic indices on these parts. The orbital kernel condition
and the data of the transport remain inputs.
