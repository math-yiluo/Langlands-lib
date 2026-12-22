# The signed unitary group in arbitrary dimension

The matrix convention for the quasi-split unitary groups in Atobe, Gan,
Ichino, Kaletha, Mínguez and Shin, arXiv:2410.13504v3, Appendix A.3, uses
the signed antidiagonal $J$ in dimension $d$. In zero-based indexing its
entry in row $i$ and column $\bar i=d-1-i$ is $(-1)^i$. For a quadratic
field extension $E/F$ and its nonidentity automorphism $c$, the group equation is
$$ c(g)^t J g = J. $$
`SignedUnitary.mem_unitary_iff` identifies this equation with the unitary
condition for the algebra involution constructed here. The identity also
holds for the identity automorphism, though that choice does not give the
intended quadratic descent.

For a commutative coefficient algebra with involutive automorphism $q$,
`matrixInvolution` sends $M$ to the matrix with entries
$(-1)^{\bar i+\bar j} q(M_{\bar j,\bar i})$. Over a field this equals
$J^t q(M)^t J$. Reversing the summation index in a matrix product shows
antimultiplicativity, since each intermediate sign occurs twice. Applying
the formula twice gives the identity because $i+\bar i$ is constant.
These proofs include the empty matrix and require no division by two.

`groupScheme` uses the unitary scheme of the algebra with involution,
with an arbitrary finite basis of the matrix algebra over $F$. Following
the tensor construction of `QuasiSplitUnitary`, `pointsEquiv` gives its
points on a test scheme with global sections $R$ as unitary matrices over
$E\otimes_F R$. On pure tensors the coefficient change sends $r\otimes M$
to $(M_{ij}\otimes r)_{ij}$ and intertwines the adjoints. Tensor induction
and `pointsEquiv_naturality` give compatibility with pullback.
