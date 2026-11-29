# Intertwining on smooth real standard jets

`RealStandardJetIntertwiningStatement` concerns the actual smooth vectors of
two finite Banach jets of real standard modules. It assumes that a weakly
analytic family between the compact-finite models intertwines the affine
real Lie actions and the compact actions near zero. Suppose its normalized
Taylor coefficients extend to continuous linear maps of the undeformed
smooth models. Then convolution with those extended coefficients, expressed
in smooth jet coordinates preserving the Banach values, intertwines the full
real general linear group.

`exists_jetCoordinates` obtains the value-preserving product coordinates from
`BanachJetTopology`. The exponent formula identifies the degree-zero
representation with the undeformed standard representation.
`map_smoothCoefficientJetMap` first works on the dense tuples of compact-finite
vectors. `RealStandardJetLie` identifies the Lie action with the base operator
and a one-step shift. `WeakTaylorAffineIntertwiner` gives the corresponding
identity for every Taylor coefficient. Associativity of truncated coefficient
convolution proves commutation with this Lie action. The compact action is
coordinatewise and the Taylor coefficients commute with it by the same
coefficient identity with zero linear increments. Continuity extends both
commutation identities to all smooth jets. `SmoothRealGroupIntertwining`
then gives equivariance for the actual group action.
