# The standard exterior basis under the pinned CM crossing

`crossing_exteriorBasis` computes the crossing isomorphism used in the
pinned Kottwitz representation on the standard exterior basis. It sends
the basis vector of a subset `U` to the basis vector of `crossingIndex U`
with coefficient one. `crossingIndex U` is the complement of `U` with the
ambient indices reversed. The proof expands the wedge pairing into a
determinant and permutes its columns to put the complementary block last in
reverse order. For each column in that block, the earlier larger column
indices account for its signed antidiagonal coefficient. The resulting
determinant agrees with the exterior dot product after applying the signed
antidiagonal, which proves the formula by nondegeneracy.

`frameBasisWeight T` is the cocharacter with multiplier exponent one and
coordinate one exactly outside each subset `T τ`. This is the weight of the
tensor basis vector of `T` for the inverse torus action.
`exists_frameBasisWeight_iff` characterizes these weights as the binary
cocharacters with multiplier exponent one and `h (τ, true)` ones at each
label `τ`. `frameBasisWeight_injective` shows that the weight determines the
index.

On tensor basis indices, `frobBasisPerm` combines the crossing with the
permutation of the exterior factors, and `frobOp_basis` shows that the
Frobenius operator permutes the standard tensor basis accordingly.
`frameBasisWeight_frobBasisPerm_symm` shows that the inverse basis
permutation pulls back the weight along the CM permutation. The norm on
cocharacters concatenates the successive Frobenius blocks, so iterating the
frame action gives the norm of length `f * j` and the scalar
`s^(f * j * hodgeDim h)`. `trace_frameFrobenius_pow` sums the resulting
diagonal entries over the indices fixed by the power of the permutation.

This follows the representation `r_μ` and the Frobenius action on its
weight lines in Kottwitz (1984), Lemma 2.1.2 and §2.3. The right-frame
transport is the one expressed in `KottwitzFramePolynomial`.
