# Holomorphy from rank-one exchanges

`normalizedHolomorphic_of_rankOneInversions` treats a permutation of an ordered family
of irreducible admissible blocks over a p-adic field. For each inversion \((i,j)\), it
assumes holomorphy of the normalized exchange of blocks \(i\) and \(j\) at their two
coordinates of the given parameter. It gives holomorphy of the normalized permutation
operator at that parameter. Here holomorphy means existence of a normalized rational
presentation with denominator nonzero at the point. The lemma formalizes the
factorization into rank-one exchanges used by Mœglin–Waldspurger, *Le spectre résiduel
de GL(n)*, §I.6.3, printed p. 622 (`moeglin-waldspurger-1989-residual-spectrum`).

`rankOneBlocks` puts two representations on the standard ordered two-block shape.
`holomorphic_iff_of_block_data_eq` transports holomorphy between equal ordered block
data, using equality of the total ranks, block sizes, representations, permutation
and parameter.

`adjacentSwap_holomorphic_of_rankOne` merges the two adjacent positions into a single
coarse block and uses singleton refinements at all other positions. Local reversal
exchanges the two merged factors and acts by the identity on the singleton factors.
`blockDiagonalHolomorphy` lifts these holomorphic local operators. Transport along the
flattening coordinates identifies the result with the original adjacent exchange.

For a general permutation, the proof inducts on its inversion count. An adjacent
descent gives the first exchange and reduces the inversion count of the remaining
permutation by one. The length-additive inversion formula identifies the inversions
of the remaining permutation with inversions of the original permutation after
relabeling. The length-additive normalized cocycle identifies the composed rational
presentation with the normalized operator. Its denominator is the product of the
two denominators evaluated in their respective parameter orders, so it remains
nonzero at the point.
