# Characteristic polynomial of cyclic restriction of scalars

Henniart–Herb, *Automorphic induction for GL(n) (over local nonarchimedean
fields)* (1995), §§3.1–3.2, printed pp. 139–140, use the restriction
embedding and the Galois conjugates of the roots of the characteristic
polynomial to define the transfer factor. Here
`charpoly_restrictionMatrixAlgHom` gives the polynomial factorization
for this embedding in independent field universes.

The [basis comparison](CyclicInductionRestriction.md) identifies the
restricted matrix with the base-field action on the column space.
`cyclicRestrictionCoordinates` tensors that column space with `E`
and evaluates each coordinate at all Galois embeddings. The powers
of the generator index the embeddings because the order of the
generator equals the extension degree. Evaluation gives an
isomorphism by the [split separable tensor product](../Algebra/SeparableTensorProof.md).
On a pure tensor `a ⊗ x`, the block indexed by `i` has entries
`a * σ^i(x_j)`.

The formula on pure tensors identifies the scalar extension of the
restricted action with block diagonal action by the entrywise
Galois conjugate matrices. Transport by the coordinate isomorphism
preserves the characteristic polynomial, and the determinant of
the block diagonal characteristic matrix is the product of the
determinants of its blocks. A separable restricted characteristic
polynomial stays separable under scalar extension, so its
identity-embedding factor is separable. Thus a matrix regular
semisimple after restriction of scalars is regular semisimple over
its own coefficient field.
