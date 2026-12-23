# A global Hecke bound for assembled products

In Arthur, *The endoscopic classification of representations*, §3.5,
p. 161, the global family preceding (3.5.9) has a prescribed local test
at each place of a finite set and the hyperspecial unit outside it. The
finite support in (3.5.9) is to depend only on the local Hecke types.
`HeckeProductBoundsStatement` supplies the change of bounds needed here.
It concerns the test functions, independently of spectral finiteness.

Fix a localization and for each active global datum choose
`CompactCoordinates`. Its endoscopic target is ordinary. Local transport
pulls tests back by an isomorphism of the groups of points, up to a
fixed scalar at each place. One may take these scalars to be one in
compatible normalizations. The bound is independent of any nonvanishing
or positivity condition on them. The compact at infinity maps into the
chosen local compacts. One open subgroup at finite places also maps into
those compacts and into the prescribed unit subgroups outside the finite
set. The outside factor is `HeckeData.outsideValue`, retaining the inverse
central character on the central translates of the unit.

For each choice of the finite-dimensional coefficient spaces at the
local data, the conclusion gives a single `FamilyBound` for all assembled
products of local compatible families of these types. In particular,
both archimedean translation actions have a common finite-dimensional
coefficient space and both finite translations have a common open level
at each active datum. The projection to every inactive datum is zero.
