# Block sizes under permutation inclusion of covered Levis

The image of the first coordinate of each source block defines a map to the
blocks of the target shape. If the permutation carries every source block
into one target block, the size of a target block is the sum of the sizes
of its source blocks. The proof counts coordinates in that block using the
two block-index equivalences and the permutation.

For covered Levis, the transvection criterion in
`CoverLeviParabolicGeometryProof` shows that a permutation lift carrying one
Levi into another has this block inclusion property. Surjectivity of the
projection lets the proof test inclusion on a lift of each transvection.
A common divisor of the source block sizes therefore divides each target
block size. In the cuspidal geometric lemma, this condition applies to
any stratum whose permuted source Levi is contained in the target Levi.
