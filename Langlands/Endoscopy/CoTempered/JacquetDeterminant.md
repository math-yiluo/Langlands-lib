# Determinants of presented keys in an ordinary family

The comparison of residual parameters in AGIKMS, §§7.4–7.5, pp. 129–132
([arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3)), uses the same
classical family before and after taking derivatives. This module derives
the corresponding catalog determinant equality used by `JacquetRetained`
from `PacketTable.Presents` and `PacketTable.OrdinaryDeterminants`.
The statements are internal matrix and catalog results.

For a multiset of blocks and an element $z$ of the Arthur source,
`PacketTable.blockEigenvalues` takes the multiset union of the roots of
the block characteristic polynomials. In particular, a block contributes
once for each occurrence. The product is `blockDet`, and the $k$-th power
sum is the sum of the block traces at $z^k$. Both identities follow by
induction on the block multiset, using the determinant and power-trace
formulas for a complex matrix.

`Presents.eigenvalues` compares this multiset to the roots for any
representative of the key. Conjugation preserves the traces. Applying the
presentation to every $z^k$ gives equal power sums, and invertibility rules
out zero roots. The multiset equality follows from
`Cohomology.Weights.multiset_eq_of_eventual_powerSums_eq`. Taking products
gives `Presents.blockDet_eq`, including in dimension zero.

`OrdinaryDeterminants.sameFamily` compares two such keys $x,y$ with
$x.G$ and $y.G$ in the same family and with trivial field extension.
Choose representatives satisfying the standard form and determinant tests.
For odd special orthogonal and symplectic groups both determinants are
trivial. In the even orthogonal case the family condition equates the
specified discriminants. The unitary case is excluded by the field
extension. Evaluation on the Weil elements with both special linear
coordinates equal to the identity now gives equal products of block
determinants. The surjection in `OrdinaryDeterminants` converts those
equalities into equality of the two catalog characters.
