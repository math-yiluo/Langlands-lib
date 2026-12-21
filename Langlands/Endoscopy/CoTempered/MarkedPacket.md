# The marked occurrence in the maximal induction

At the lower left of the diagram of AGIKMS, Theorem 6.5.1 (Step 1,
pp. 114–115), the paired map has to act on the induction of the
specified residual member. `PacketSeries.Binary` records an equivalence
from the marked induction to this product model and the pointwise
intertwining of the paired maps.

`marked` uses `StarBlockModelStatement` and an `IsBlockModel` witness.
The mark gives the induction identification at its inducing occurrence.
Rewriting the entire existential statement moves the smoothness proof
and the induced representation together to the occurrence of the given
summand. The operator identification is required for that same summand.
To use the block comparison before constructing the upper arrows, take
the standard module with the identity inclusion and identity endomorphism,
and compose its head map with the given embedding into the induction.
These auxiliary maps only supply the unused fields of `StarMaps`.
The `StarAt` conditions use the occurrences, the induction model and the
paired map. No property of the auxiliary upper arrows is transferred
to the diagram.

`Binary.image` changes from the product induction to the compact series
of `PacketSeries`. Applying its inverse change of coordinates reduces
`Binary.action` to `maximal_selfMap` and the intertwining in `Binary`.
This gives the normalized map followed by its extension in the stated
order. The comparison assumes the geometric and twist data of
`PacketSeries.Parameters`.
