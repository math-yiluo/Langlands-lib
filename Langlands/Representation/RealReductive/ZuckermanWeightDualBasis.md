# Weight bases dual under a sesquilinear pairing

Given a weight basis $b$ with finite-dimensional weight spaces, `weightGram` sends $b_i$ to the sum of $B(b_i,b_j)b_j$ over indices of the same weight. Finiteness of the weight space makes this a finite sum. If distinct weight spaces are orthogonal, its coordinate at $j$ on any $x$ is $B(x,b_j)$.

If $B$ is injective in its first argument, the operator is injective. It commutes with the Cartan action. Its restriction to each finite-dimensional weight space is therefore bijective, and its image contains the whole basis. The inverse takes the original basis to the basis dual for $B$, preserving weights.

`exists_weightDualBasis` also compares entries of operators $a,d$ satisfying $B(ax,y)=-B(x,dy)$. The entries for $a$ on the dual basis are negatives of the conjugate transposed entries for $d$ on the original basis. The theorem records the resulting equivalence for nonzero entries. This argument needs no positivity.
