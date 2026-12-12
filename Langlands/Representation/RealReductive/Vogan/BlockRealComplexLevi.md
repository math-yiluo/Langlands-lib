# The complex Levi of the merged real flag

For the merged flag of Mœglin–Waldspurger I.7, printed p. 626, the two opposite complex blocks have the same size and are exchanged by real conjugation. In the paired basis a real block diagonal matrix is consequently determined by its first block. Its second block is the entrywise conjugate of the first.

`blockRealComplexLevi` gives the resulting topological group equivalence between the real normalizer and the complex general linear group of one block. The forward map uses the matrix with the two conjugate blocks, conjugates back to the real basis and takes its real entries. Applying this construction to a complex inverse gives the inverse of the resulting real matrix. Conversely, restricting a real normalizing matrix and its inverse to the first block gives the required complex unit. Both maps are continuous by their entry formulas.
