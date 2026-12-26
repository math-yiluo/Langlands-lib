# Proof of the full centralizer equality

`genericLeviCentralizer` follows the cocharacter weight calculation of the
module `Langlands.Endoscopy.SimultaneousTransfer.LeviSeparation`, redone so
that it works over arbitrary test schemes; the proof does not import that
module. In particular the proof does not require a smoothness criterion for
the centralizers.

Embed the affine group in some $\mathrm{GL}_n$ by a closed immersion, using
`affineLinearEmbeddingStatement`, and conjugate the representation by
`exists_matrix_innerIso_comp_eq_diagonalCocharacter` so that
$\chi(t)$ becomes $D(t)=\operatorname{diag}(t^{e_i})$. The image $A$ of
$x$ is block diagonal for these weights, by
`centralizer_diagonalCocharacter`. Consider the operator
$L(Y)=AYA^{-1}$ on matrices over $k$. For each pair of distinct weights,
exclude the parameters with $t^{e_j-e_i}$ an eigenvalue of $L$. There are
finitely many eigenvalues and finitely many roots for each nonzero power,
using inversion for negative exponents.

Let $R$ be a commutative $k$-algebra. A matrix $X$ commuting with the image
of $D(t)A$ satisfies $A X A^{-1}=D(t)^{-1}X D(t)$ over $R$. If $X_{ij}$
were nonzero with $d=e_j-e_i\ne 0$, choose a $k$-linear form on $R$
detecting it. Apply this form entrywise and keep just the entries with
column weight minus row weight equal to $d$. This operation commutes with
left and right multiplication by block diagonal matrices over $k$.
Applied to the preceding identity it gives a nonzero eigenvector of $L$
with eigenvalue $t^d$, contrary to the exclusion. Thus $X$ is block diagonal.

Apply the calculation with $R$ the ring of global sections of each test
scheme. Naturality of the representation identifies the pullback matrices,
and `Dynamic.mem_centralizer_comp_iff` reflects centralization through the
embedding. Every point centralizing the translate thus commutes with the
cocharacter. Cancel its value at $t$ to see that the point centralizes $x$.
The reverse inclusion follows by multiplying the two commutation identities.
