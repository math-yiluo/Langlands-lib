# Naturality for maps between twisted inducing blocks

`inducedTwistedBlockMap` induces a family of actual intertwining maps between
the determinant-twisted inducing factors. The two outer parameter tuples may
differ. Evaluation applies the tensor product of the given linear maps.

`IsIntertwiningIntegral.congr_of_twistedBlockMaps` uses
`IsIntertwiningIntegral.congr_of_eval` for a fixed block permutation.
Naturality of tensor reindexing puts the target evaluation in the source
factor order, so the scalar integration tests agree under the same linear map
on each side.
