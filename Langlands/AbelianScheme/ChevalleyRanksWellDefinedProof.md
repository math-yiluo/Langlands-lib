# Comparing the geometric ranks and computing their sum

`Langlands.AbelianScheme.chevalleyRanksWellDefined` proves
`ChevalleyRanksWellDefinedStatement`. The argument combines uniqueness of
the geometric Chevalley quotient with the smooth dimension of an open
neighbourhood of the unit. This is the dimension calculation used to relate
the two rank loci in `ChevalleyRankSemicontinuityStatement`.

Existence is `exists_chevalleyRanks_baseChange`. Fix a smooth geometrically
connected relative identity component `H` of `P`. It remains an identity
component after every base change. We can therefore use the fibre of `H` as
the source of the quotient at each geometric point.

To justify this last assertion, `GeometricChevalley.quotient_dimension`
starts with the surjection in a rank witness. Its source is smooth and
connected over a field, hence quasi-compact. Dominance implies flatness here
by `DominantHomFlat.flat_of_isDominant`, since the abelian target is reduced
and locally Noetherian and the map is quasi-compact and locally of finite
type. The fppf quotient has the same smooth relative dimension `t` as its
kernel. Composing it with the structure map of the abelian variety gives
smooth relative dimension `t + a`. In `on_component` the isomorphism between
two representatives of the identity component transports the quotient and
this dimension. The induced kernel isomorphism preserves smooth dimension,
affineness and connectedness.

For two witnesses over one point, `common_point` chooses a point of the
fibre product of the field spectra and takes an algebraic closure of its
residue field. Base change to that field preserves both quotient and kernel
dimensions. The two iterated base changes of `H` are isomorphic by
composition of pullbacks. The comparison theorem for geometric Chevalley
quotients then identifies both abelian targets and both kernels. Uniqueness
of smooth dimension on these nonempty schemes gives equality of both ranks.

Finally choose an open chart of `H` of smooth dimension `d` containing the
unit at the given point. Its image is open because `H` is smooth. For any
geometric point meeting the image, `chart_dimension` compares two smooth
dimensions on the nonempty pullback of the chart. Base change gives `d`,
while the open immersion into the fibre of `H` gives `t + a`. Thus this
image is the required neighbourhood of constant sum.
