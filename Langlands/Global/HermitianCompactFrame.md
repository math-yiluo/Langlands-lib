# Compact bounds on frame isometries

`exists_compact_frameUnitary` is a consequence of the topology in `HermitianUnitaryTopology` and the coordinate formula for `framePair`. The coefficient algebra is finite free over a Hausdorff topological commutative ring and carries its module topology. The frame coefficient $a$ is a unit. `HasPointwiseCompactBounds` asks that the images of each vector under a family of isometries lie in a compact set depending on the vector. Under this hypothesis the whole family lies in a compact subset of the unitary group.

Indeed a finite basis turns pointwise bounds into a compact bound on the endomorphisms by continuous linear reconstruction. For the inverses, pairing the three standard image columns against a given vector recovers the inverse image coordinates, with the last two interchanged and the first multiplied on the left by $a^{-1}$. This gives the same kind of compact bound on the inverse endomorphisms. The closed embedding into the product of endomorphisms and opposite endomorphisms now gives the conclusion.

`IsFrameSplitting.compact_bound` needs bounds only on the three image columns in the splitting. The splitting and each isometry commute with right multiplication, so the image of any fixed vector is a continuous combination of these columns.
