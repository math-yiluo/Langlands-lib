# Transporting the residual unitary pairing

`unitaryResidualParity` proves `UnitaryResidualParityStatement`. The module also proves three auxiliary results in the namespace `UnitaryBlocks`, which the main proof applies.

## Auxiliary results

`UnitaryBlocks.det_eq_one_of_transpose_eq_sign_mul`: if $B$ and $A$ are invertible complex $m\times m$ matrices with $B^t=(-1)^{m-1}BA$, then $\det A=1$. Taking determinants gives $\det B=(-1)^{m(m-1)}\det B\det A$. The exponent $m(m-1)$ is even, including in degree zero where the natural subtraction gives $0$. Canceling the nonzero determinant of $B$ gives the claim.

`UnitaryBlocks.quadratic_eq_neg_one_of_ne_one`: a quadratic character $q$ (an element of `Classification.Quadratic`) with $q(s)\neq 1$ has $q(s)=-1$, because $q(s)^2=1$.

`UnitaryBlocks.conjugatePairing_of_forUnitary`: let $\rho$ be a representation of the Arthur source of $\ker q$ with conjugate parity $(-1)^{m-1}$ for the conjugation data `quadraticAction q`, as in `ForUnitary`. Let $s$ satisfy $q(s)\neq 1$. Then there is an invertible matrix $B$ such that, whenever $y=s^{-1}xs$ in $\ker q$ and $d$ is in the Deligne $\mathrm{SL}_2$,
$$\rho((y,d),1)^tB\rho((x,d),1)=B,$$
and, when $s^2\in\ker q$, $B^t=(-1)^{m-1}B\rho((s^2,1),1)$.

Write $w$ for the lift chosen in `quadraticAction`. Both $w$ and $s$ have character value $-1$, so $a=w^{-1}s$ belongs to the kernel. Change the lift by the element $((a,1),1)$ of the Arthur source. By `parityChangeLift` the parity $(-1)^{m-1}$ holds for the changed conjugation data. Expanding the changed data gives conjugation by $s^{-1}$ on the first coordinate, the identity on the two special linear factors, and distinguished element $((s^2,1),1)$. The matrix form of parity, `parityMatrix`, then gives an invertible Gram matrix satisfying both equations, after the Arthur coordinate is set to the identity.

## The main proof

`unitaryResidualParity` takes the Arthur representative of $\psi$ satisfying the unitary condition in `Index.Fits` and the tempered representative whose restriction gives the specified parameter $\phi_0$. Equality of their classes supplies an intertwining matrix. Writing the tempered representative as the conjugate of the Arthur representative by this matrix, `parityChangeBasis` gives it the same parity.

The hypothesis that $s$ lies outside the Weil subgroup of $D$ means $q(s)\neq 1$, since that subgroup is the kernel of $q$. `UnitaryBlocks.conjugatePairing_of_forUnitary` gives the matrix $B$ for the tempered representative. The equality of the kernel with the Weil subgroup and the identification of the restriction with $\phi_0$ in the hypotheses transport both equations to $\phi_0$. Finally `UnitaryBlocks.det_eq_one_of_transpose_eq_sign_mul`, applied to the transported transpose equation, gives $\det\phi_0(s^2,1)=1$.
