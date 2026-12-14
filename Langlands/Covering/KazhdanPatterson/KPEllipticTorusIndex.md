# The power and scalar index in a rational elliptic torus

`kpEllipticTorusIndex` proves `KPEllipticTorusIndexStatement`. Let $F$ be a nonarchimedean local field of characteristic zero containing a primitive $n$th root of unity, with $r,n>0$. Let $T$ be a rational Weyl torus in $\mathrm{GL}_r(F)$ given by the centralizer of a regular elliptic element. Put $m=\mathrm{scalarCenterExponent}(n,r,c)$ for $c\in\mathbb Z$ and write $C$ for `kpCharacterLiftConstant F r n c`.

If a subgroup $U$ of $T$ consists exactly of the products $y^n(u^m I)$ for $y\in T$, $u\in F^\times$, then $U$ has finite index, $C>0$, and
$$
[T:U]=(n/C)^2.
$$

## Derivation

For the regular elliptic element $g$, put $E=F[X]/(\operatorname{charpoly}(g))$. Irreducibility makes $E$ a field. By `regularMatrixCentralizerAlgebra`, it has degree $r$ and evaluation at $g$ identifies it with the matrix commutant. The proof restricts evaluation to units. Every element of $T$ has a preimage, necessarily nonzero since the matrix is invertible and $r>0$. The algebra homomorphism sends the image of $u\in F^\times$ to the scalar matrix $uI$.

The resulting group isomorphism pulls $U$ back to the product of the power subgroup and the scalar subgroup in `kpEllipticPowerIndex`. Give $E$ its finite extension local field structure and use the finite-dimensional module topology theorem. The field index formula now applies, and the index is unchanged by pullback along the isomorphism.
