# Block shapes under a Levi permutation

`eq_shape_of_uniform_conjugatesLevi` proves that a standard Levi conjugate
by a permutation to a standard Levi with all blocks of one size \(d\) has
the same block shape. The permutation induces a bijection between the
blocks that preserves their sizes, so both shapes have the same number of
blocks, all of size \(d\).

`blockMap_lt_of_same_coarse_block` applies the ordering condition for a
minimal representative to the first coordinates of two fine blocks within
one coarse block. The fine block map is injective, so these two fine blocks
keep their relative order. These are the shape and ordering facts used
with the block description of the geometric lemma in Bernstein–Zelevinsky,
*Induced representations of reductive p-adic groups I*, §6.4.
