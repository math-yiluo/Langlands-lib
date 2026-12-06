# Weyl group of the general linear product

The character action fixes the scalar coordinate and permutes each matrix block independently. It is faithful because the indicator functions of the individual coordinates distinguish permutations of the exponent lattice.

The permutations that exchange two distinct entries in one block generate the product of the permutation groups. The proof first generates each factor by transpositions and then assembles the factors by the finite product. The reflections of `diagonalRootDatum` act by these same transpositions, so `diagonalWeylGroupEquiv` identifies the product with the reflection group.

Both the determinant of the character action and the product of the signs in the blocks are multiplicative and take the value \(-1\) on each generating transposition. Thus `det_diagonalPermutationAction` computes the integer determinant as the product of those signs.
