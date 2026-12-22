# A split subtorus in the signed unitary basis

`SignedUnitary.diagonalTorus` maps the split torus of rank $n$ to the
signed unitary scheme in dimension $2n$ or $2n+1$. The `SplitBC.Family`
parameter selects only the indexing convention for the dimension,
with `.sp` even and `.oddSO` odd. In the signed basis the entries are
$$ t_1,\ldots,t_n,\quad [1],\quad t_n^{-1},\ldots,t_1^{-1}, $$
where the middle entry occurs only in odd dimension. This is the split
part of the diagonal in the matrix model of AGIKMS, Appendix A.3.

On a test scheme with ring of global sections $R$ we take these entries
in $E\otimes_F R$ by extension from $R$. Scalar conjugation fixes them.
Reversal thus takes each diagonal entry to its inverse, and the signs in
the adjoint cancel. Naturality in the test scheme gives a homomorphism.
The scalar map into the tensor product is injective by flatness over the
field. Reading the first $n$ entries therefore proves monicity.
For nontrivial conjugation, `isSplitSubtorus_diagonalTorus` uses the
closed immersion theorem for monic torus homomorphisms into affine groups
locally of finite type.

An integral function $m$ on the indices with $m(\bar i)=-m(i)$ is determined
by its first half. `weight` takes that half in the split cocharacter lattice.
`cocharacter_matrix` computes the resulting composite with the torus on
all test schemes. Its $i$-th entry on the diagonal is $t^{m(i)}$ after
scalar extension. `rationalMatrixCoordinates_cocharacter` specializes the
same formula to the signed rational matrix coordinates.
