# Geometry of the simple intertwining integral

`unramifiedSimpleCellGeometry` chooses a generic cocharacter presenting the
rational Borel. By `mem_simpleRelativeReflections` in
`UnramifiedSimpleReflectionsProof`, the inverse image of the specified Weyl
class under `relativeWeylEquiv` is a simple relative reflection. Unfolding the
quotient equivalence gives a normalizer representative on rational points
mapping to the given level representative. `simple_cell_of_lift` from
`RationalBorelSimpleCell` now gives the embedding, disjointness and closedness
of the union required by `UnramifiedSimpleCellGeometry`.

The cell supplies the geometric input to the support argument for the
intertwining integral in Casselman (1980), §3, printed p. 397, with the
normalization of Keys (1982), §2, printed p. 398.
