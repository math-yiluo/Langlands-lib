# Face comparison from a Levi embedding

For the ordinary terms of Halleck-Dubé, Lemma 16.14, equation (16.2.2),
p. 154, an identification of the two local groups can be specified
before any orbital representatives have been selected. This module
combines the centralizer description of face Levis with the rational
class transport in `GeometricClassIso`.

`LocalLevi.FaceEmbedding` consists of a group scheme morphism $j$ from
the smaller group to the ambient group representing the centralizer of
the given cocharacter, with the integral subgroup and Lie lattice equal
to the respective inverse images. It also specifies a base Levi
isomorphism from the original Levi to the smaller group's base Levi,
commuting with inclusion into the ambient group.

For an integral pinning and a direction vanishing on the base Levi
roots, the cell Levi represents the same centralizer. The canonical
isomorphism between representatives commutes with the inclusions of
the base Levis by monicity. If the two rational base vectors correspond
geometrically over the separable closure, `FaceEmbedding.faceIso` uses
the resulting class equivalence and rational corrections to match all
representatives. The point equation follows from equivariance of the
differential. `preservesLevi` and `preservesLevi_hom` identify the
recovered base Levi map with the inverse of the specified isomorphism,
so character pullback can use the given coordinates.
