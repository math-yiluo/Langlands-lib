# Compact Cartan subgroups of connected groups

`connectedCompactCartanEquiv` identifies the compact Cartan subgroup with the
Cartan subgroup of the zero group when the ambient group is connected.
The Cartan polar decomposition has zero split factor for a compact Cartan,
so the Cartan subgroup equals its compact part.

The normalizer in the zero group then maps onto the compact Cartan
normalizer. The Cartan subgroup is an exponential image by
`ellipticCartanSubgroupExp`, so every element fixing the Lie algebra pointwise
centralizes the compact Cartan subgroup. This gives a surjection from the
finite Cartan Weyl group onto the compact Weyl quotient.

The complex norm of a continuous character on the compact Cartan is one by
compactness and multiplicativity. Its differential is therefore imaginary.
The positive half sum is imaginary as well, so every Harish-Chandra
parameter is imaginary valued on this Cartan.
