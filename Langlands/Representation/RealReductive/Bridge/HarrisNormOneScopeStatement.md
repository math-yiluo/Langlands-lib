# The real reductive scope of the Harris norm-one group

`harrisNormOneRealReductive` restricts the linear realization of the Harris
similitude group to its zero subgroup. `normOneZeroGroupEquiv` identifies its
carrier with the slice \(\{g:\nu(g)^2=1\}\) by the identity on the underlying
similitude points. The rank alternative in `HarrisNormOneScopeStatement` says
that \(n\geq 3\) or that there is a second real place. In this range the
multiplier is positive, so this slice is the multiplier-one group.

The proposition supplies the three scope conditions for the real reductive
Euler–Poincaré and index functions. The group fills its real polynomial hull
and its identity component is Zariski dense there, in the sense of
`RealReductiveGroup.IsConnectedRealPoints`. Its carrier is topologically
connected. Its own zero subgroup is the whole carrier.

This is a derived comparison. For the realized similitude group the
description of the zero subgroup as the character-square locus in the hull
is `splitComponentProduct`. On the Harris slice, positivity is
`CentralSimpleUnitaryData.realMultiplier_positive`, and connectedness of the
multiplier kernel is `connectedSpace_multiplier_ker`. Kottwitz describes the
similitude group and the role of the split centre in the real-place test in
§1, printed pp. 654–655, and the opening of §3, printed p. 658.

Kottwitz, *On the λ-adic representations associated to some simple Shimura
varieties*, Invent. Math. 108 (1992), 653–665.
Source ID `kottwitz-1992-lambda-adic-simple-shimura`.
File `Kottwitz--On the lambda-adic representations associated to some simple Shimura varieties--1992.pdf`.
SHA256 `749af5541a59187e6f9d1089dec9a0e591a2059173da739c7384ff3a7d0dd799`.
