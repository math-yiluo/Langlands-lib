# Counting the terms on paired blocks

`Langlands.Endoscopy.Tempered.pfaffianBlocks` proves
`PfaffianBlocksStatement`.

Pull the sum back along the coordinate bijection. A permutation sending
the ends of any one pair to different blocks has a zero factor. Every
remaining permutation is determined uniquely by a permutation of the
blocks and a permutation of the two ends for each block. Surjectivity
on blocks and injectivity on each pair suffice by finiteness.

Permuting the blocks contributes the square of a sign, equal to one.
Each orientation reversal negates the entry and contributes a negative
sign to the permutation. The signs therefore cancel, leaving the product
of the upper entries. Summing this common value over the $n!$ orders and
$2^n$ orientation choices, where $n=|J|$, gives the formula.
