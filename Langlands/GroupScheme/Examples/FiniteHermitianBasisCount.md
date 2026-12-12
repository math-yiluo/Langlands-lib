# Counting ordered orthonormal bases over finite fields

The number of ordered orthonormal families of length \(n\) in a
nondegenerate \(n\)-dimensional Hermitian space is the product of the
numbers of norm-one vectors in dimensions \(1\) through \(n\).

`card_orthonormalFamilies` splits an ordered family into its first
vector and the remaining family in the orthogonal complement of that
vector. A norm-one vector spans a nondegenerate line. Its orthogonal
complement is nondegenerate and has dimension one less. The induction
therefore counts the same number of tails over every choice of first
vector. The equivalence `normOneEquiv` counts those choices in
orthonormal coordinates.
