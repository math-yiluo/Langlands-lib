# Degree in dual Witt coordinates

`VirtualDatum.FrameDegreeStatement` concerns an isogeny $f:B\to B^\vee$
over an algebraically closed field of characteristic $p$. Choose a finite
Dieudonné source, a coherent duality on it, and any isomorphism of the
$p$-divisible group of the dual with the Cartier dual tower. For any Witt
basis $v$ of the integral contravariant module of $B$, let $e$ be the dual
basis after extending to the Witt fraction field. The matrix
$$
 O_{ij}= e_i\bigl(\operatorname{frameOperator}(f)(e_j)\bigr)
$$
has nonzero determinant of Witt order $v_p(\deg f)$, with the degree taken
as the finite flat rank at any point of the target.

This is the determinant version of `FiniteDieudonneRealization.IsogenyIndexStatement`.
The input of the operator is a functional. The integral comparison
`weilDualLift` converts it to a vector for the dual abelian scheme, to which
contravariant pullback by $f$ applies. Precomposition by this integral
isomorphism leaves the image unchanged. The formula uses the cokernel
length as in `wittOrder_matrix_eq_index`.
