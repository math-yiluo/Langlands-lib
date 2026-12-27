# A genuine character and one family of maximal torus lifts

The comparison in Kaletha, arXiv:2209.14357,
§4.3 and Proposition 4.5.1 (pp. 63, 65–67 of v2), uses a group character
whose parameter can be restricted to the torus of the comparison. Here we
consider the group itself with a central parameter, as in the case of a
splitting. The finite order $n$ can be arbitrary and nonzero.

`LocalCharacterStatement` takes `CentralEvaluationStatement` and
`CentralRestrictionStatement` as premises. Fix a field of characteristic
zero with a topology, a projection to its absolute Galois group, a normalized
family of torus correspondences, and bounded cochain lifting for every torus.
Assume `CommonCover` for an admissible presentation of the connected
reductive group. The statement gives one splitting of the presentation,
the two central extensions in `HasBothCovers`, and the finite pushout for
each character $x$ of the pseudo-fundamental group into $μ_n$. The finite
extension is topologically exact and central. Its projection is a covering
map and the lift of the simply connected group is continuous over the
derived map.

Suppose $x$ represents a label $t$ admitting a parameter cochain. There is
one family `LocalTorusMaps` of continuous homomorphisms to the group cover,
indexed by the choices of maximal torus with their simply connected
preimages. For every parameter cochain $u$ of $t$ there is a continuous
genuine character $μ$ trivial on the simply connected lift. The assertion
`HasGroupParameter` says that on every such torus the restricted character
of the pseudo-fundamental group represents the pulled-back label, the
square of covering groups is cartesian, and the restriction of $μ$ is
genuine with parameter the pullback of $u$. The definition uses evaluation
on the universal torus cover. It makes no assertion of uniqueness of a
family among all cartesian maps.
