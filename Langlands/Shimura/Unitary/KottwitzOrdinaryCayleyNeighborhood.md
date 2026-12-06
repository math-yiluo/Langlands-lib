# Topology of ordinary centralizer Cayley boxes

`isCompact_chartImage_cayley_base` proves compactness of the
Cayley image of a compact set of coordinates on which Cayley points
exist. The chart formula expresses the unit part using inversion on
the open set of units of the local algebra. Together with the
multiplier formula and the embedding of the centralizer into the
product of the algebra and the field, this gives continuity of the
Cayley map on the coordinate set.

`chartImage_cayley_base_mem_nhds_one` shows that the image of
every positive-radius coordinate ball in a tangent basis contains an
identity neighbourhood. For a point near the identity, the proof takes
a local continuous square root of its multiplier, using the strict
inverse function theorem for squaring at \(1\). After dividing the unit
part by that root, the ordinary inverse Cayley formula recovers the
tangent vector. The centralizer equation and the involution relation
put this vector in the ordinary centralizer tangent space. Its
coordinates in the basis are continuous at the identity and vanish
there. The proof uses the Cayley relation from `KottwitzCayleyChart`
and the tangent space from `KottwitzOrdinaryCentralizerTangentSpace`.
