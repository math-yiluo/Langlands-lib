# Hermitian diagonalization over a rational division algebra

For a division algebra $D$ over $\mathbb Q$ with involution $\theta$, use the
transpose involution $X^*$ from `SimilitudeMatrixAdjoint`. In the convention
of column vectors, `gramCongruence` sends $G$ to $P^*GP$. This formula comes
from substituting $Px,Py$ into the pairing $x^*Gy$. It preserves invertibility
and hermitian symmetry, and successive changes compose by multiplication.

`exists_gramCongruence_diagonal` proves that every invertible hermitian $G$
with finite index set admits such a congruence to a diagonal matrix whose
entries are symmetric units of $D$. The proof is hermitian elimination.
Keep a set of active indices, with all other rows already diagonal. If all
active diagonal entries vanish, a nonzero entry $G_{ij}$ in an active row
exists by invertibility. Symmetry makes $j$ active too. Replace column $i$
of the basis by $e_i+e_j G_{ij}^{-1}$. Its self-pairing equals $1+1$, which
is nonzero by the embedding of $\mathbb Q$.

For the resulting pivot $H_{ii}\ne 0$, add to each other basis vector $e_k$
the vector $-e_i(H_{ii}^{-1}H_{ik})$. This clears row $i$ off the diagonal
without changing inactive vectors. Both operations are invertible because
their differences from the identity square to zero. Strong induction by
erasing $i$ gives a diagonal matrix. Its invertibility rules out zero rows,
and hermitian symmetry fixes each diagonal entry.
