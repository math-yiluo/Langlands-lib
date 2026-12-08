# Proof of the adjacent shift identity in compact coordinates

`exponentWeight_eq_blockFlatWeight` identifies the compact change-of-exponent
multiplier with the block flat weight. The tail Gram determinant for a block
cut is the Borel tail Gram determinant for the corresponding coordinate
cut. Summing the successive Borel logarithmic differences over a block
leaves the difference at the two ends of the block. The equality of
multipliers follows by exponentiating the weighted sum of these differences.

`exponentWeight_refinement` compares two multipliers by passing to singleton
weights. A coordinate inherits the same exponent from its refined block as
from the containing coarse block, so the two singleton parameters agree.

`exponentWeight_parabolic_mul` applies the flat weight's Iwasawa formula
to a parabolic times compact factorization. The Levi projection and its
determinant character are multiplicative.

`adjacentCompactExponentShift` applies these identities to the two consecutive
refinements of the merged shape, before and after the transposition. An
exponent shift equal on the exchanged slots descends to the merged shape.
The signed Weyl representative belongs to its parabolic and is unitary,
so its determinant character is one. The inversion radical belongs to
the unipotent radical for the permuted fine shape, so its Levi projection
is one. This proves equality of the source and target weights at every
group argument, including a Levi chart point times a compact element.
