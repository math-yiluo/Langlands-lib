# Closed semisimple orbits in split charts

`isClosed_range_splitChart_conj` shows that every member of the stable
class of a geometrically semisimple point has closed ordinary conjugacy
class in the split base group. `isClosed_range_splitChart_twistedConj`
shows that every point whose ordered norm belongs to that stable class
has closed twisted conjugacy class in the split extension group.

Geometric semisimplicity gives a simultaneous diagonal form for the
geometric matrix components. The diagonal entries are algebraic over
the chart's base field by the identification with \(\mathbb Q_p\).
The product of their distinct minimal polynomials is separable in
characteristic zero and annihilates each diagonal matrix. Polynomial
evaluation respects conjugation, so the same polynomial annihilates the
geometric matrices of the base point, every member of its stable class,
and every ordered norm associated to the class. The injective geometric
coordinate maps descend the zero evaluation to the corresponding tensor
algebra. The base and extension charts preserve scalar coefficients and
therefore carry that identity to each upper matrix factor.

The ordinary conjugacy classes in the upper factors are closed by
`isClosed_range_unitConj_of_separable`. For the extension factors,
`extensionCoordinates_norm` identifies the ordered norm with the cyclic
norm in each coordinate. The same ordinary closedness theorem applies to
these norms. `isClosed_range_cyclicTwistedConj_of_closedNorm` then gives
closedness of the twisted factor orbits. The rank-one multiplier has
singleton ordinary classes and uses the same cyclic argument on the
extension. The split coordinate homeomorphisms transport the products of
these closed sets to the respective chart groups.

The polynomial construction and the transport through the charts are
derived from the Library's definitions of geometric semisimplicity,
stable conjugacy, and ordered norm association. The twisted step uses
the cyclic norm argument of `Langlands.BaseChange.SemisimpleOrbitClosed`.
