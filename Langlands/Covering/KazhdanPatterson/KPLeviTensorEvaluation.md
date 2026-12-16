# Evaluation of a spherical vector in a tensor product

For the common group $P$ in `KPLeviPresentation`, `HasTensorMap` asks for a linear map $T$ from the ambient representation to the external tensor product of the block representations. It must be nonzero on the chosen vector $x$ and satisfy

$$
T(\tau(j(p))v)=w(p)\left(\bigotimes_i \rho_i(b_i(p))\right)T(v).
$$

This is the transformation law suggested by evaluation at the identity for normalized induction. `DetectsOutside` is a separate group condition. For $g\notin j(P)K$ there must be $p$ with block images in the levels and weight one such that $j(p)g=\zeta(z)gu$ with $u\in K$ and $\chi(z)\ne 1$.

`HasTensorMap.isProduct` assumes both properties, compatibility of the lifts, the central action through $\chi$, and a $K$-fixed $x$. For each block assume a vector $y_i$ and level-invariant functional $L_i$ with $L_i(v)y_i=v$ on the fixed space. The theorem constructs a functional $Q$ with $Q(x)=1$ such that $Q(\tau(g)x)$ satisfies `IsProduct` for the functions $L_i(\rho_i(-)y_i)$.

The block lifts show that $T(x)$ is fixed separately under every block level. By `FiniteTensor.map_eq_of_forall_fixed`, the tensor product of $v\mapsto L_i(v)y_i$ fixes $T(x)$. On pure tensors, hence by linearity on all tensors, this operator contracts by $\bigotimes_i L_i$ and multiplies the pure tensor of the $y_i$ by the result. The contraction of $T(x)$ is therefore nonzero. Compose this contraction with $T$ and divide by its value at $x$ to get $Q$. Equivariance gives the product on the cell. Off the cell, the translation from `DetectsOutside` preserves the contracted value by level invariance and also multiplies it by $\chi(z)$, forcing zero.

This internal result derives the scalar evaluation and support from a tensor intertwiner and the stated group conditions. Existence of the intertwiner on a specific representation is a hypothesis.
