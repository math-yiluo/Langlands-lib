# Transferring a family with prescribed inner products

For families $x_i$ and $y_i$ in Hilbert spaces $E$ and $F$ over the same real
or complex field, `gramGraph` is the closed span of $(x_i,y_i)$ in the
Hilbert direct sum. `gramTransfer` sends $z$ to the second coordinate of the
reflection of $(z,0)$ across that subspace. This construction gives a
contraction for any two indexed families, including infinite families.

If the Gram matrices agree entrywise, `gramTransfer.apply` sends $x_i$ to
$y_i$ and `gramTransfer.adjoint_apply` sends $y_i$ back to $x_i$ by the
adjoint. Indeed, $(x_i,y_i)$ lies in the reflecting subspace, while
$(x_i,-y_i)$ is orthogonal to every generator by the Gram identity. Hence
reflection swaps $(x_i,0)$ and $(0,y_i)$. Preservation of inner products
then gives the adjoint identity. No independence assumption is needed.

`gramTransfer.adjoint_comp` identifies $A^*A$ with orthogonal projection
onto the closed span of the first family. The equality on generators
extends to the closed span by continuity. For $z$ perpendicular to the
first family the reflection simply negates $(z,0)$, so $A z = 0$.

This is an elementary Hilbert space construction for passing from a Gram
identity on truncated automorphic rows to a single bounded operator on the
ambient space.
