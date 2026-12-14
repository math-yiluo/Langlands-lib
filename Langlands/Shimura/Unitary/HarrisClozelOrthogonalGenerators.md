# Matrix units from rational isometries

`IsAntiDiagonalIsometry` means that the inverse of an invertible rational matrix
is its transpose across the opposite diagonal. This is the isometry condition
for the symmetric form with ones on the opposite diagonal and zeros elsewhere.
`single_mem_of_antiDiagonalIsometries` shows that any rational matrix subalgebra
containing all these isometries contains every matrix unit.

## Origin and proof

The opposite diagonal is the form in an unramified unitary chart. On rational
matrices the field conjugation in the chart acts trivially. The lemma isolates
the elementary algebra needed to pass from the isometries to matrix entries.

For an index $i$ different from its reversal $i'$, the diagonal isometry $D_i$
scales the corresponding pair by $2$ and $1/2$ and fixes the other coordinates.
The combination $4(D_i-1)/3+2(D_{i'}-1)/3$ gives $E_{ii}$. At a fixed index
use the sign change there and take $(1-D_i)/2$. For positive dimension $n$,
write $J$ for the matrix of all ones. The reflection $1-2J/n$ is an isometry
because it is invariant under opposite transposition and $J^2=nJ$. Thus $J$
belongs to the subalgebra, giving $E_{ij}=E_{ii}JE_{jj}$.
