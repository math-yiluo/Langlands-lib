# The reciprocal complex gamma product for an intertwining integral

For the permutation \(w\) of \(\mathrm{GL}_r(\mathbb C)\), the input
root coordinates are pairs \(i<j\) with \(w(j)<w(i)\). Each pair
contributes the reciprocal complex gamma factor with argument
\(n(s_i-s_j+|k_j-k_i|/2)\). The argument is the root-power argument
from `KPComplexSimpleNormalization`. `kpComplexIntertwiningStrip`
imposes \(-1<n\operatorname{Re}(s_i-s_j)\) on these pairs.

The normalization in Kazhdan–Patterson, *Metaplectic forms* (1984),
§§I.6 and II.1 uses complex rank-one factors in length-additive
composition. Here `permutationInversions_mul_of_length_additive`
splits the pairs of \(uv\) into the pairs of \(v\) and the pairs of
\(u\) transported by \(v^{-1}\). The product therefore multiplies
the factor for \(v\) in the original parameters and that for \(u\)
in the permuted parameters. The strip gives the two corresponding
systems of inequalities. An adjacent swap has the singleton
inversion set, so its factor and its inequality reduce to those of
the adjacent pair.
