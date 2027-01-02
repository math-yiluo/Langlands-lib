# Solving unipotent displacement in a parameter algebra

Let $U$ be an affine unipotent group scheme locally of finite type over $\mathbb R$. For a set $X$ fix a real subalgebra $S$ of the real functions on $X$. For each $x\in X$ take an algebraic automorphism $\alpha_x$ of $U$ with differential $A_x$, and a target $z_x\in U(\mathbb R)$.

`RealPolynomialDisplacementStatement` assumes that all coefficients of $A_x$ lie in $S$, that there is a $q\in S$ with $q(x)\det(1-A_x)=1$ everywhere, and that every regular function evaluated at $z_x$ belongs to $S$. Then
$$
\alpha_x(w)^{-1} w = z_x
$$
has a unique solution $w=g_x$ at every parameter, and every regular function evaluated at $g_x$ also belongs to $S$.

This is an internal form of the polynomial inversion argument used for the change of variables in Arthur, *The local behaviour of weighted orbital integrals*, §3, pp. 236–237, around (3.1). The order of multiplication here gives linear displacement $1-A_x$. In unitriangular exponential coordinates multiplication has linear leading term along a finite invariant filtration. Successive corrections by the inverse of $1-A_x$ therefore suffice. Its adjugate and $q$ require only operations in $S$. In the real height problem one can use the restriction of `wallAlgebra` to a regular parameter set. The statement itself assumes no chosen height, topology or measure and does not assert extension across singular parameters.
