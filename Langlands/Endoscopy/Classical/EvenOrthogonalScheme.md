# The even special orthogonal scheme in binary plane coordinates

For a characteristic zero field $F$, $m\geq 0$ and $d\in F^\times$,
`EvenOrthogonal.MatrixModel.scheme m d` gives the connected special
orthogonal group in the coordinates of `EvenOrthogonalMatrixModel`.
The model follows AGIKMS, §§1.1–1.2 (pp. 16–17) and Appendix A.3
(pp. 140–141), for the connected group used in Appendix C.1.
The matrix $J$ of `gramUnit m d` pairs opposite outer coordinates with
coefficient one. Its middle plane has matrix $\operatorname{diag}(2,-2d)$.
There is no square class restriction on $d$.

The scalar quadratic scheme uses row vectors. Accordingly `rowForm` uses
$Q=J^{-1}$. Its polarization $2Q$ is invertible. Taking norm-one
isometries gives connected reductivity by `reductive_scalarEven_normOne`.
On each test scheme the matrix map on points of the scalar norm-one scheme
is injective and natural. It defines `embedding` into the general linear
group, a closed immersion by the closed image theorem for monomorphisms.

`matrix_range` identifies its image on arbitrary tests. With coefficients
mapped into the ring of global sections, the quadratic equation requires
$gQg^t-Q$ to be alternating. This matrix is symmetric and two is a unit,
so it must vanish. The equality $gQg^t=Q$ is equivalent to $g^tJg=J$ by
exchanging the two factors of a product equal to the identity. The norm
condition is exactly $\det g=1$.
