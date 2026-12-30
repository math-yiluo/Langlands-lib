# Injectivity from fixed vectors in a finite direct sum

This is a linear algebra argument for comparing finite decompositions of
pair modules. It applies to the outer inductions of `CuspidalSmallestSubmodule`
in the comparison of real and cohomological summands in Vogan,
*Representations of Real Reductive Lie Groups* (1981), Theorem 6.6.15,
printed pp. 420–421. The criterion is derived here from the smallest
submodule property and finite block elimination.

`HasInvertibleStabilizers` requires that every intertwining endomorphism
fixing a nonzero vector be bijective. An admissible module with a smallest
nonzero submodule has this property. Choose a vector in the smallest
submodule as in `SmallestSubmodule.exists_vector`. If the endomorphism
kills that vector, its difference from the identity is invertible, which
contradicts the fixed vector assumption. Thus the endomorphism is itself
invertible.

Suppose each summand of a finite biproduct has this property. For a finite
set of indices, assume an endomorphism fixes some nonzero vector in each
of the corresponding summands. `kernel_on_finset` shows that a vector
supported there whose image projects to zero at every index in that set
is zero. Eliminate one index at a time. The diagonal block there fixes the
chosen vector and so has an inverse. Subtract from the operator its column
times that inverse times its row. The resulting operator kills the whole
eliminated summand and still fixes all the other chosen vectors. The
induction hypothesis kills the remaining coordinates of the kernel vector,
and invertibility of the diagonal block kills its last coordinate.
`injective_of_fixed_vectors` applies this to the full index set.
