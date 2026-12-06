# Permutations of diagonal entries in elliptic Harris stable classes

`harrisPermutedDiagonalPoint` forms a real diagonal point by precomposing the
diagonal tuple at each place with a permutation. It has the same multiplier
as the original diagonal point. At fixed multiplier and fixed permutations
the construction is continuous, by continuity of each coordinate evaluation
and of the diagonal point construction.

`HarrisPermutedDiagonalClassesStatement` identifies the ordinary classes in
the stable class of a diagonal elliptic semisimple Harris point with the
ordinary conjugacy classes of its permuted diagonal points. It also says
that the equivalence relation on families of permutations is the same for
all diagonal tuples with distinct entries at each place.

At every place the permutation matrix intertwines the original diagonal
matrix and the permuted one. The complex splitting turns these matrices
into a stable conjugator. In the other direction, ordinary diagonalization
of a point in the stable class gives a tuple with the same characteristic
polynomial as the given diagonal tuple. Matching the two multisets of
roots gives a permutation at each place. The real matrix coordinates
determine the resulting permuted point.

For tuples with distinct entries, a nonzero entry of a real intertwining
matrix forces the source and target permutation indices at that entry to
agree. Replacing the tuples preserves these index equalities, so the same
real element still intertwines the permuted points. Applying this argument
in both directions for two injective tuples gives the stated equivalence.
